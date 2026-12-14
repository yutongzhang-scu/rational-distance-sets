import RationalDistance.GeneralPosition
import RationalDistance.GeometricPrime

/-! Construction of the filter of general tuples from a prime affine
model. Opens are detected by polynomial inequalities on a finite
product. The parameter space is not assumed to be the full affine space. -/
noncomputable section
namespace RDS
open Filter Set MvPolynomial
variable {K L : Type} [Field K] [Field L] {d m r : ℕ}

lemma Separate.mul {p q : (Fin m → Vec L d) → L} (hp : Separate p) (hq : Separate q) :
    Separate (fun x => p x * q x) := by
  intro x i
  obtain ⟨a,ha⟩ := hp x i
  obtain ⟨b,hb⟩ := hq x i
  exact ⟨a*b,fun z => by simp only [ha,hb,map_mul]⟩

lemma Separate.subtuple {p : (Fin r → Vec L d) → L} (hp : Separate p)
    (j : Fin r ↪ Fin m) : Separate (fun a => p (a ∘ j)) := by
  intro x i
  by_cases hi : ∃ l, j l = i
  · obtain ⟨l,rfl⟩ := hi
    obtain ⟨q,h⟩ := hp (x ∘ j) l
    refine ⟨q,fun z => ?_⟩
    simp only [← h]
    apply congrArg p
    funext u
    by_cases he : u = l
    · subst u; simp
    simp [Function.update_of_ne he,Function.update_of_ne (j.injective.ne he)]
  push_neg at hi
  refine ⟨C (p (x ∘ j)),fun z => ?_⟩
  simp only [eval_C]
  apply congrArg p
  funext u
  simp [Function.update_of_ne (hi u)]

theorem intersect_product {S : Set (Vec L d)} (hs : PrimeEquations S)
    {p q : (Fin m → Vec L d) → L} (hp : Separate p) (hq : Separate q)
    (x y : Fin m → Vec L d) (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S)
    (hx' : p x ≠ 0) (hy' : q y ≠ 0) :
    ∃ z, (∀ i, z i ∈ S) ∧ p z ≠ 0 ∧ q z ≠ 0 := by
  suffices ∀ s : Finset (Fin m), (∀ i ∉ s, x i = y i) →
      ∃ z, (∀ i, z i ∈ S) ∧ p z ≠ 0 ∧ q z ≠ 0 by
    exact this Finset.univ (by simp)
  intro s
  induction s using Finset.induction_on generalizing x y with
  | empty =>
    intro he
    have h : x = y := funext fun i => he i (by simp)
    exact ⟨x,hx,hx',h.symm ▸ hy'⟩
  | @insert i s hi ih =>
    intro he
    obtain ⟨a,ha⟩ := hp x i
    obtain ⟨b,hb⟩ := hq y i
    have hn : ¬Vanishes S (a*b) := by
      intro hv
      rcases hs.2 _ _ hv with hu | hu
      · exact hx' (by simpa using (ha (x i)).trans (hu _ (hx i)))
      exact hy' (by simpa using (hb (y i)).trans (hu _ (hy i)))
    unfold Vanishes at hn
    push_neg at hn
    obtain ⟨w,hw,hn⟩ := hn
    rw [map_mul] at hn
    have update (v : Fin m → Vec L d) (h : ∀ i, v i ∈ S) :
        ∀ j, Function.update v i w j ∈ S := by
      intro j
      by_cases hj : j = i
      · subst j; simpa using hw
      simpa [Function.update_of_ne hj] using h j
    apply ih (Function.update x i w) (Function.update y i w) (update x hx) (update y hy)
      (by rw [ha]; exact left_ne_zero_of_mul hn) (by rw [hb]; exact right_ne_zero_of_mul hn)
    intro j hj
    by_cases hji : j = i
    · subst j; simp
    simp [Function.update_of_ne hji,he j (by simp [hji,hj])]

lemma prime_geometric (f : K →+* L) {S : Set (Vec K d)} (hs : PrimeEquations S) :
    PrimeEquations (geometric f S) := by
  letI := f.toAlgebra
  have tr (p : Poly L d) :
      Vanishes (geometric f S) p ↔ Vanishes ((fun x => f ∘ x) '' S) p := by
    constructor
    · rintro h _ ⟨x,hx,rfl⟩
      exact h _ (geometric_mem f hx)
    exact fun h _ hx => density p (fun x h' => h _ (mem_image_of_mem _ h')) hx
  simp only [PrimeEquations,tr]
  exact prime_base_change f hs

def principalFilter {S : Set (Vec L d)} (hs : PrimeEquations S) (m : ℕ) :
    Filter (Fin m → Vec L d) where
  sets := {V | ∃ p : (Fin m → Vec L d) → L, Separate p ∧
    (∃ y, (∀ i, y i ∈ S) ∧ p y ≠ 0) ∧ ∀ y, (∀ i, y i ∈ S) → p y ≠ 0 → y ∈ V}
  univ_sets := by
    have hn : S.Nonempty := by
      by_contra h
      exact hs.1 fun x hx => (h ⟨x,hx⟩).elim
    obtain ⟨x,hx⟩ := hn
    exact ⟨fun _ => 1,fun _ _ => ⟨1,by simp⟩,
      ⟨fun _ => x,fun _ => hx,one_ne_zero⟩,fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨p,hp,hn,hm⟩ h
    exact ⟨p,hp,hn,fun y hy hz => h (hm y hy hz)⟩
  inter_sets := by
    rintro _ _ ⟨p,hp,⟨x,hx,hn⟩,hu⟩ ⟨q,hq,⟨y,hy,hm⟩,hv⟩
    obtain ⟨z,hz,hz1,hz2⟩ := intersect_product hs hp hq x y hx hy hn hm
    exact ⟨_,hp.mul hq,⟨z,hz,mul_ne_zero hz1 hz2⟩,
      fun u h hn => ⟨hu u h (left_ne_zero_of_mul hn),hv u h (right_ne_zero_of_mul hn)⟩⟩

def general {S : Set (Vec L d)} (hs : PrimeEquations S) : GeneralTuples (Vec L d) where
  generic := principalFilter hs
  proper := by
    intro m
    constructor
    intro he
    have hx : ∅ ∈ principalFilter hs m := by rw [he]; simp
    obtain ⟨_,_,⟨y,hy,hn⟩,h⟩ := hx
    exact h y hy hn
  subtuple := by
    intro m r j V h
    obtain ⟨p,hp,⟨y,hy,hn⟩,hu⟩ := h
    have hne : S.Nonempty := by
      by_contra h
      exact hs.1 fun x hx => (h ⟨x,hx⟩).elim
    obtain ⟨z,hz⟩ := hne
    let x := Function.extend j y (fun _ => z)
    have he : x ∘ j = y := funext fun i => j.injective.extend_apply y (fun _ => z) i
    have hx : ∀ i, x i ∈ S := by
      intro i
      by_cases hi : ∃ t, j t = i
      · obtain ⟨t,rfl⟩ := hi
        change (x ∘ j) t ∈ S
        rw [he]
        exact hy t
      simpa [x,Function.extend,hi] using hz
    exact ⟨_,hp.subtuple j,⟨x,hx,by rw [he];exact hn⟩,
      fun w hw hw' => hu _ (fun i => hw (j i)) hw'⟩

theorem realizes_general (f : K →+* L) {S : Set (Vec K d)} (hs : PrimeEquations S) :
    RealizesOpens f S (general (prime_geometric f hs)) := fun _ _ h => h

end RDS


