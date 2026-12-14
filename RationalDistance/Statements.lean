import RationalDistance.References
import Mathlib.RingTheory.Nullstellensatz

/-! Affine formulations of the numbered results and consequences of the main
theorem. This file also removes the choice of a dense set of geometric points
from the input to Theorem 3.1. -/
noncomputable section
namespace RDS
open MvPolynomial Chord Canonical Set
variable {K : Type} [Field K] {n d k B : ℕ}

theorem LowGenusCurve.trdeg_eq_one {V : Set (Vec ℂ n)} (h : LowGenusCurve V B) :
    Algebra.trdeg ℂ (CoordRing V) = 1 :=
  CurveSet.trdeg ⟨h.positiveDim,h.integral,h.dim⟩

theorem CurveCover.closure_dimension (h : CurveCover n B)
    (S : Set (Space n)) (hs : RationalDistances S) :
    Algebra.trdeg ℂ (CoordRing (zar ((complexify ∘ coord) '' S))) ≤ 1 := by
  obtain ⟨r,V,b,hV,_,hc⟩ := h S hs
  apply (dimension_iff_trdeg _).mp
  apply dimension_zar
  apply (AlgebraicDimensionLEOne.finset_iUnion Finset.univ V fun i => (hV i).dim).mono
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,hi⟩ := hc x hx
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_univ i,hi⟩⟩

/-- The uncorrected degree of the homogeneous linear system. Cancelling
base points in the projective extension can only lower this bound. -/
def Chart.weight (C : Chart K d) (D : ℕ) : ℕ := if C.cubic then 3*D else D

theorem Chart.weight_le (C : Chart K d) (D : ℕ) : C.weight D ≤ 3*D := by
  unfold Chart.weight
  split <;> omega

/-- Formula (1.1) with a set of distinct exceptional points, one degree for
each map and an explicit affine-span equality in the original coordinates. -/
def Presentation (n B : ℕ) : Prop :=
  ∀ S : Set (Space n), RationalDistances S →
    S = ∅ ∨ ∃ d ≤ n, ∃ (A : Frame n d) (E : Finset (Vec ℚ d))
      (t : ℕ) (C : Fin t → Chart ℚ d) (D : Fin t → ℕ),
      let T := (↑E : Set (Vec ℚ d)) ∪ ⋃ i, (C i).points
      A.Adapted S ∧ (∀ i, (C i).good ∧ (C i).degreeLE (D i)) ∧
      E.card + t + ∑ i, (C i).weight (D i) ≤ B ∧
      (A.point ⁻¹' S ⊆ T) ∧ Compatible A.G T ∧ S ⊆ A.point '' T ∧
      RationalDistances (A.point '' T) ∧ affineSpan ℝ (A.point '' T) = affineSpan ℝ S

theorem ArithmeticStructure.presentation (h : ArithmeticStructure n B) : Presentation n B := by
  classical
  intro S hs
  rcases S.eq_empty_or_nonempty with he|he
  · exact Or.inl he
  obtain ⟨d,hd,A,ha,e,t,D,E,C,hcost,hg,hsub,hc⟩ := h S hs he
  let U := Finset.univ.image E
  have hu : U.card ≤ e := by simpa using (Finset.card_image_le (s := Finset.univ) (f := E))
  have heq : (↑U : Set (Vec ℚ d)) ∪ ⋃ i, (C i).points = unionOf E C := by
    ext x
    simp [U,unionOf]
  have ht : S ⊆ A.point '' unionOf E C := by
    intro x hx
    obtain ⟨z,rfl⟩ := ha.2.2 hx
    exact ⟨z,hsub hx,rfl⟩
  refine Or.inr ⟨d,hd,A,U,t,C,fun _ => D,?_⟩
  dsimp only
  rw [heq]
  refine ⟨ha,hg,?_,hsub,hc,ht,(A.lift_compatible _).mpr hc,A.span_eq ha ht⟩
  have hw : ∑ i, (C i).weight D ≤ ∑ _i : Fin t, 3*D :=
    Finset.sum_le_sum fun i _ => (C i).weight_le D
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    mul_comm t (3*D)] at hw
  omega

theorem equations_zeroLocus [IsAlgClosed K] (I : Ideal (Poly K d)) (hi : I.IsPrime) :
    equations (zeroLocus K I) = I := by
  have he : equations (zeroLocus K I) = vanishingIdeal K (zeroLocus K I) := by
    ext P
    exact Iff.rfl
  rw [he]
  exact MvPolynomial.IsPrime.vanishingIdeal_zeroLocus I

namespace References
variable [LinearOrder K] [IsStrictOrderedRing K] {I : Ideal (Poly K d)}
    {p : Vec K d} {G : Gram K d} {S : Set (Vec K d)}

/-- All geometric points of the affine variety defined by I. -/
def geometricPoints (I : Ideal (Poly K d)) : Set (Vec (AlgebraicClosure K) d) :=
  zeroLocus (AlgebraicClosure K)
    (Ideal.map (MvPolynomial.map (algebraMap K (AlgebraicClosure K))) I)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem prime_geometricPoints (hgi : GeomPrime I) : PrimeEquations (geometricPoints I) := by
  have hi := hgi (AlgebraicClosure K) (algebraMap K _)
  apply Ultra.prime_of_equations
  rw [geometricPoints,equations_zeroLocus _ hi]
  exact hi

theorem theorem_3_1 (form : FormalCoordinates K (AlgebraicClosure K))
    (cal : ProjectiveCalculus K (AlgebraicClosure K))
    (hg : Positive G) (hi : I.IsPrime) (hgi : GeomPrime I)
    (hk : 2 ≤ k) (hd : Algebra.trdeg K (Poly K d ⧸ I) = (k : Cardinal))
    (T : SmoothAt I p k) :
    GeometricCovers (G.map (algebraMap K (AlgebraicClosure K))) (geometricPoints I)
      (prime_geometricPoints hgi) :=
  geometric_theorem_3_1 form.formal cal.resolution hg hi hgi hk hd T _
    (equations_zeroLocus _ (hgi _ _))

theorem corollary_3_2 (sm : GenericSmooth K) (form : FormalCoordinates K (AlgebraicClosure K))
    (cal : ProjectiveCalculus K (AlgebraicClosure K)) (bc : GroundChange K)
    (hg : Positive G) (bl : AffineBL (gt K)) (hc : Compatible G S) :
    Algebra.trdeg K (CoordRing (zar S)) ≤ 1 :=
  (dimension_iff_trdeg _).mp (dimension_zar
    (distance_dimension sm form.formal cal.resolution bc hg bl hc))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem proposition_4_2 [CharZero K] (sm : GenericSmooth K) (tc : TangentCotangent K)
    (cl : Classification K) (line : LineAction K) (ell : EllipticAction K)
    (hf : CurveFiniteness (genus K)) (hc : Compatible G S)
    (hd : Algebra.trdeg K (CoordRing S) ≤ 1) : Completion G S :=
  RDS.proposition_4_2 ((low_genus cl line ell).curves sm tc).theory hf hc
    ((dimension_iff_trdeg S).mpr hd)

end References
end RDS
