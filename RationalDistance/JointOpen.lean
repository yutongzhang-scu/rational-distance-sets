import RationalDistance.ZariskiFilter
import Mathlib.RingTheory.Nullstellensatz

/-! Genuine principal opens in products of affine varieties, with a
joint polynomial in all the variables. -/
noncomputable section
namespace RDS
open Filter MvPolynomial Set
variable {K L : Type} [Field K] [Field L] {m d r : ℕ}

def Joint (p : (Fin m → Vec L d) → L) : Prop :=
  ∃ q : MvPolynomial (Fin m × Fin d) L, ∀ a, p a = eval (Function.uncurry a) q

lemma Joint.separate {p : (Fin m → Vec L d) → L} (hp : Joint p) : Separate p := by
  obtain ⟨q,hq⟩ := hp
  intro a i
  let y := fun b : Fin m × Fin d => if b.1 = i then (X b.2 : Poly L d) else C (a b.1 b.2)
  refine ⟨aeval y q,fun z => ?_⟩
  rw [hq]
  change aeval (Function.uncurry (Function.update a i z)) q = aeval z (aeval y q)
  rw [comp_aeval_apply]
  congr 2
  funext b
  rcases b with ⟨j,l⟩
  by_cases he : j = i
  · subst j; simp [y]
  simp [y,he]

lemma Joint.mul {p q : (Fin m → Vec L d) → L} (hp : Joint p) (hq : Joint q) :
    Joint (fun x => p x * q x) := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  exact ⟨a*b,fun x => by simp only [map_mul,ha,hb]⟩

lemma Joint.reindex {p : (Fin r → Vec L d) → L} (hp : Joint p) (j : Fin r → Fin m) :
    Joint (fun a => p (a ∘ j)) := by
  obtain ⟨q,hq⟩ := hp
  refine ⟨rename (fun b => (j b.1,b.2)) q,fun a => ?_⟩
  dsimp only
  rw [eval_rename,hq]
  rfl

lemma Joint.single (q : Poly L d) : Joint (fun a : Fin 1 → Vec L d => eval (a 0) q) :=
  ⟨rename (fun i => (0,i)) q,fun _ => by rw [eval_rename]; rfl⟩

def PrincipalOn (S : Set (Vec L d)) (V : Set (Fin m → Vec L d)) :=
  ∃ p, Joint p ∧ (∃ a : Fin m → Vec L d, (∀ i, a i ∈ S) ∧ p a ≠ 0) ∧
    ∀ a, (∀ i, a i ∈ S) → p a ≠ 0 → a ∈ V

variable {X : Set (Vec L d)}

lemma PrimeEquations.nonempty (h : PrimeEquations X) : X.Nonempty := by
  by_contra hn
  exact h.1 fun x hx => (hn ⟨x,hx⟩).elim

def zFilter (hx : PrimeEquations X) (m : ℕ) : Filter (Fin m → Vec L d) where
  sets := {V | PrincipalOn X V}
  univ_sets := by
    obtain ⟨x,hm⟩ := hx.nonempty
    exact ⟨fun _ => 1,⟨1,by simp⟩,⟨fun _ => x,fun _ => hm,one_ne_zero⟩,fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨p,hp,hn,hs⟩ h
    exact ⟨p,hp,hn,fun a ha he => h (hs a ha he)⟩
  inter_sets := by
    rintro _ _ ⟨p,hp,⟨x,hx',hn⟩,hs⟩ ⟨q,hq,⟨y,hy,hm⟩,ht⟩
    obtain ⟨z,hz,h1,h2⟩ := intersect_product hx hp.separate hq.separate x y hx' hy hn hm
    exact ⟨_,hp.mul hq,⟨z,hz,mul_ne_zero h1 h2⟩,fun a ha h =>
      ⟨hs a ha (left_ne_zero_of_mul h),ht a ha (right_ne_zero_of_mul h)⟩⟩

def zGeneral (hx : PrimeEquations X) : GeneralTuples (Vec L d) where
  generic := zFilter hx
  proper := by
    intro m
    constructor
    intro he
    have hh : ∅ ∈ zFilter hx m := by rw [he]; simp
    obtain ⟨_,_,⟨a,ha,hn⟩,h⟩ := hh
    exact h a ha hn
  subtuple := by
    intro m r j V h
    obtain ⟨p,hp,⟨y,hy,hn⟩,hu⟩ := h
    obtain ⟨z,hz⟩ := hx.nonempty
    let x := Function.extend j y (fun _ => z)
    have he : x ∘ j = y := funext fun i => j.injective.extend_apply y (fun _ => z) i
    have hmem : ∀ i, x i ∈ X := by
      intro i
      by_cases hi : ∃ t, j t = i
      · obtain ⟨t,rfl⟩ := hi
        change (x ∘ j) t ∈ X
        rw [he]
        exact hy t
      simpa [x,Function.extend,hi] using hz
    exact ⟨_,hp.reindex j,⟨x,hmem,by rw [he];exact hn⟩,
      fun w hw hw' => hu _ (fun i => hw (j i)) hw'⟩

theorem zRealizes (f : K →+* L) {S : Set (Vec K d)} (hs : PrimeEquations S) :
    RealizesOpens f S (zGeneral (prime_geometric f hs)) := by
  intro n P h
  obtain ⟨p,hp,hm,he⟩ := h
  exact ⟨p,hp.separate,hm,he⟩

lemma principal_hit (hx : PrimeEquations X) (q : Poly L d) (hn : ¬Vanishes X q) :
    ∀ᶠ a in (zGeneral hx).generic 1, eval (a 0) q ≠ 0 := by
  unfold Vanishes at hn
  push_neg at hn
  obtain ⟨x,hx',hn⟩ := hn
  exact ⟨_,Joint.single q,⟨fun _ => x,fun _ => hx',hn⟩,fun _ _ h => h⟩

lemma zGeneral_mem (hx : PrimeEquations X) (m : ℕ) :
    ∀ᶠ a in (zGeneral hx).generic m, ∀ i, a i ∈ X := by
  obtain ⟨x,h⟩ := hx.nonempty
  exact ⟨fun _ => 1,⟨1,by simp⟩,⟨fun _ => x,fun _ => h,one_ne_zero⟩,fun _ ha _ => ha⟩

lemma equations_null [IsAlgClosed L] (I : Ideal (Poly L d)) (hp : I.IsPrime) :
    equations (zeroLocus L I) = I := by
  haveI := hp
  exact MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := L) I

lemma geometric_ideal (f : K →+* L) (S : Set (Vec K d)) :
    equations (geometric f S) = Ideal.map (MvPolynomial.map f) (equations S) := by
  letI := f.toAlgebra
  rw [equations_map]
  exact le_antisymm (equations_anti (by rintro _ ⟨x,hx,rfl⟩; exact geometric_mem f hx))
    (fun P hp _ hx => density (K := K) P (fun x h => hp _ (mem_image_of_mem _ h)) hx)

end RDS
