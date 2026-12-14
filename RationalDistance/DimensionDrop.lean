import RationalDistance.Completion
import RationalDistance.GeometricMain

/-! §3. The dimension argument on rational points. The general type predicate
is indexed by the equations of an affine model. The Zariski closure of the
point set need not have been supplied with a decomposition. -/
noncomputable section
namespace RDS
open Set MvPolynomial
variable {K : Type} [Field K] {d m : ℕ}

abbrev BirationalType (K : Type) [Field K] := ∀ n : ℕ, Ideal (Poly K n) → Prop

/-- Non-density, tested on prime affine models presented by an infinite
Zariski dense set. This is the contrapositive formulation. -/
def AffineBL (gt : BirationalType K) : Prop :=
  ∀ n (S : Set (Vec K n)), S.Infinite → PrimeEquations S → ¬ gt n (equations S)

def GenusCriterion (gt : BirationalType K) (g : Genus K) : Prop :=
  ∀ n (S : Set (Vec K n)), CurveSet S → 2 ≤ g n (equations S) → gt n (equations S)

theorem AffineBL.finiteness {gt : BirationalType K} {g : Genus K}
    (h : AffineBL gt) (hc : GenusCriterion gt g) : CurveFiniteness g := by
  intro n S hs
  exact Nat.le_of_not_gt fun hgen => h n S hs.1 hs.2.1 (hc n S hs hgen)

/-- The condition on a single tuple. No hypothesis about pairwise
compatibility enters the definition. -/
def AllLifts (gt : BirationalType K) (S : Set (Vec K d))
    (p : Fin m → Poly K d) : Prop :=
  ∀ T ⊆ locus S p, T.Infinite → PrimeEquations T → Dominates S T →
    gt (d+m) (equations T)

theorem obstruction {gt : BirationalType K} (bl : AffineBL gt)
    {S : Set (Vec K d)} (hi : S.Infinite) (hp : PrimeEquations S)
    (p : Fin m → Poly K d) (h : AllLifts gt S p) :
    ¬ (∀ x ∈ S, ∀ i, ∃ y, eval x (p i) = y^2) := by
  intro hs
  obtain ⟨T,ht,hT,hP,hD⟩ := dense_square_lift hi hp p hs
  exact bl _ T hT hP (h T ht hT hP hD)



theorem corollary_3_2 {gt : BirationalType K} (bl : AffineBL gt)
    {G : Gram K d}
    (geom : ∀ S : Set (Vec K d), S.Infinite → PrimeEquations S →
      ¬ AlgebraicDimensionLEOne S → ∃ (m : ℕ) (a : Fin m → S),
        AllLifts gt S (fun i => distPoly G (a i).val))
    {S : Set (Vec K d)} (hc : Compatible G S) : AlgebraicDimensionLEOne S := by
  revert hc
  apply prime_induction (fun T => Compatible G T → AlgebraicDimensionLEOne T)
  · exact fun T h _ => finite_dimension h
  · intro T hi hp h
    by_contra hd
    obtain ⟨m,a,ha⟩ := geom T hi hp hd
    apply obstruction bl hi hp _ ha
    intro x hx i
    rw [eval_distPoly]
    exact h hx (a i).property
  intro A B ha hb h
  exact (ha fun _ hx _ hy => h (Or.inl hx) (Or.inl hy)).union
    (hb fun _ hx _ hy => h (Or.inr hx) (Or.inr hy))

end RDS
