import RationalDistance.Horizontal

/-! Images of dense rational points under a dominant rational map.
An ultrafilter on nonempty opens of the source realizes its generic point.
This avoids choices of representatives of the individual fractions. -/
noncomputable section
namespace RDS.Ultra
open Filter Set MvPolynomial Canonical
variable {K : Type} [Field K] {n d : ℕ}

/-- A dominant rational map to a positive-dimensional geometrically
integral variety of general type, tested on one affine chart. -/
def MapsToGT (I : Ideal (Poly K n)) : Prop :=
  ∃ (_hp : I.IsPrime) (d : ℕ) (J : Ideal (Poly K d)), GeomPrime J ∧ gt K d J ∧
    ∃ f : (Poly K d ⧸ J) →ₐ[K] FractionRing (Poly K n ⧸ I), Function.Injective f

abbrev Power {α : Type} (u : Ultrafilter α) := Germ (u : Filter α) ℚ
abbrev reduceAt {α : Type} (u : Ultrafilter α) := Germ.coeRingHom (u : Filter α) (R := ℚ)

variable {α : Type} (u : Ultrafilter α)

def embedQ : ℚ →+* Power u where
  toFun c := reduceAt u fun _ => c
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def pointAt (a : α → Vec ℚ n) : Vec (Power u) n := fun i => reduceAt u fun j => a j i

theorem evalAt (a : α → Vec ℚ n) (P : Poly ℚ n) :
    eval₂ (embedQ u) (pointAt u a) P = reduceAt u (fun j => eval (a j) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval₂_C,eval_C];rfl
  | add p q hp hq => simp only [eval₂_add,map_add,hp,hq];rfl
  | mul_X p i hp => simp only [eval₂_mul,eval₂_X,map_mul,eval_X,hp];rfl

theorem closedAt (a : α → Vec ℚ n) (P : Poly ℚ n) :
    eval₂ (embedQ u) (pointAt u a) P = 0 ↔ ∀ᶠ j in u, eval (a j) P = 0 := by
  rw [evalAt]
  exact Germ.coe_eq (l := (u : Filter α)) (f := fun j => eval (a j) P) (g := fun _ => 0)

theorem generic_embedding (S : Set (Vec ℚ n)) (hs : PrimeEquations S) :
    letI := hs.isPrime
    ∃ (α : Type) (u : Ultrafilter α), Nonempty (FractionRing (CoordRing S) →+* Power u) := by
  letI := hs.isPrime
  let l := (zGeneral hs).generic 1
  letI : NeBot l := (zGeneral hs).proper _
  let v := Ultrafilter.of l
  let a := fun j : Fin 1 → Vec ℚ n => j 0
  let f := eval₂Hom (embedQ v) (pointAt v a)
  have he : RingHom.ker f = equations S := by
    ext P
    change eval₂ (embedQ v) (pointAt v a) P = 0 ↔ Vanishes S P
    rw [closedAt]
    constructor
    · intro h
      by_contra hn
      have hh : ∀ᶠ j in v, eval (a j) P ≠ 0 :=
        (principal_hit hs P hn).filter_mono (Ultrafilter.of_le l)
      exact (Ultrafilter.eventually_not.mp hh) h
    intro h
    exact ((zGeneral_mem hs 1).mono fun j hj => h _ (hj 0)).filter_mono (Ultrafilter.of_le l)
  refine ⟨_,v,?_⟩
  have h : ∃ g : CoordRing S →+* Power v, Function.Injective g := by
    unfold CoordRing
    rw [← he]
    exact ⟨f.kerLift,f.kerLift_injective⟩
  obtain ⟨g,hg⟩ := h
  exact ⟨IsFractionRing.lift hg⟩

theorem no_target_in_power (bl : BombieriLang) (J : Ideal (Poly ℚ d))
    (hg : GeomPrime J) (ht : gt ℚ d J) (f : (Poly ℚ d ⧸ J) →+* Power u)
    (hi : Function.Injective f) : False := by
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian J
  let W : NumberChart := ⟨ℚ,d,s⟩
  have hw : W.ideal = J := hs
  have h : target W := by change GeomPrime W.ideal ∧ gt ℚ d W.ideal; rw [hw]; exact ⟨hg,ht⟩
  obtain ⟨P,hp,hP⟩ := bl W h
  let q := Ideal.Quotient.mk J
  let x := fun i => f (q (X i))
  have he (R : Poly ℚ d) : eval₂ (embedQ u) x R = f (q R) := by
    have hc : embedQ u = (f.comp q).comp C := Subsingleton.elim _ _
    induction R using MvPolynomial.induction_on with
    | C c => rw [eval₂_C,hc];rfl
    | add p t ha hb => rw [eval₂_add,ha,hb,map_add,map_add]
    | mul_X p i ha => rw [eval₂_mul,eval₂_X,ha,map_mul,map_mul]
  have hh (R : Poly ℚ d) : eval₂ (embedQ u) x R = 0 ↔ R ∈ W.ideal := by
    rw [he,map_eq_zero_iff f hi,hw]
    exact Ideal.Quotient.eq_zero_iff_mem
  choose p heq using fun i => (show ∃ p, reduceAt u p = x i from
    Germ.inductionOn (x i) fun p => ⟨p,rfl⟩)
  let a := fun j i => p i j
  have ha : pointAt u a = x := funext heq
  have hall : ∀ᶠ j in u, ∀ Q : s, eval (a j) Q.val = 0 := by
    apply eventually_all.mpr
    intro Q
    apply (closedAt u a Q.val).mp
    rw [ha,hh]
    exact Ideal.subset_span Q.property
  apply hp
  rw [← hh,← ha,closedAt]
  exact hall.mono fun j hj => hP (a j) fun Q hQ => hj ⟨Q,hQ⟩

theorem no_rational_map (bl : BombieriLang) {S : Set (Vec ℚ n)} (hs : PrimeEquations S) :
    ¬MapsToGT (equations S) := by
  rintro ⟨_,d,J,hg,ht,f,hi⟩
  obtain ⟨α,u,⟨g⟩⟩ := generic_embedding S hs
  exact no_target_in_power u bl J hg ht (g.comp f.toRingHom) (g.injective.comp hi)

end RDS.Ultra
