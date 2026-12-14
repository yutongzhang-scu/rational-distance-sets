import RationalDistance.Specialize
import RationalDistance.Coordinates
import RationalDistance.Dimension

/-! §§1,5. Uniform bounds over ℚ from an unbounded-complexity existence
statement over F. The bound also controls the common homogeneous degree.
The dimension is fixed first, then maximized over 0 ≤ d ≤ n. -/
noncomputable section
open Set Filter
namespace RDS
variable {K : Type} [Field K] {n d e t : ℕ}

def unionOf (E : Fin e → Vec K d) (C : Fin t → Chart K d) : Set (Vec K d) :=
  {x | (∃ i, E i = x) ∨ ∃ i, x ∈ (C i).points}

/-! A finite union of the explicit point and curve charts has algebraic
dimension at most one. -/

theorem algebraicDimensionLEOne_unionOf {e t D : ℕ}
    (E : Fin e → Vec K d) (C : Fin t → Chart K d)
    (hdegree : ∀ i, (C i).degreeLE D) :
    AlgebraicDimensionLEOne (unionOf E C) := by
  classical
  let pieces : Fin e ⊕ Fin t → Set (Vec K d) := fun i =>
    match i with
    | Sum.inl j => {E j}
    | Sum.inr j => (C j).points
  have hEq : unionOf E C = ⋃ i, pieces i := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨j, rfl⟩ | ⟨j, hj⟩
      · exact Set.mem_iUnion.mpr ⟨Sum.inl j, Set.mem_singleton_iff.mpr rfl⟩
      · exact Set.mem_iUnion.mpr ⟨Sum.inr j, hj⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      cases i with
      | inl j => exact Or.inl ⟨j, (Set.mem_singleton_iff.mp hi).symm⟩
      | inr j => exact Or.inr ⟨j, hi⟩
  rw [hEq]
  have hpieces : AlgebraicDimensionLEOne (⋃ i ∈ (Finset.univ : Finset (Fin e ⊕ Fin t)), pieces i) :=
    AlgebraicDimensionLEOne.finset_iUnion Finset.univ pieces (by
      intro i
      cases i with
      | inl j => exact AlgebraicDimensionLEOne.singleton (E j)
      | inr j => exact Chart.algebraicDimensionLEOne (hdegree j))
  simpa using hpieces

/-- The output needed from the non-uniform curve argument over a single field. -/
def Completion (G : Gram K d) (S : Set (Vec K d)) : Prop :=
  ∃ (e t : ℕ) (E : Fin e → Vec K d) (C : Fin t → Chart K d),
    (∀ i, (C i).good) ∧ S ⊆ unionOf E C ∧ Compatible G (unionOf E C)

/-- Concrete arithmetic conclusion. Indexing E by Fin e allows repetitions.
D controls the common degree before removing any projective base divisor. -/
def Bounded (G : Gram K d) (S : Set (Vec K d)) (B : ℕ) : Prop :=
  ∃ (e t D : ℕ) (E : Fin e → Vec K d) (C : Fin t → Chart K d),
    e + t + 3 * D * t ≤ B ∧ (∀ i, (C i).good ∧ (C i).degreeLE D) ∧
    S ⊆ unionOf E C ∧ Compatible G (unionOf E C)

lemma Bounded.mono {G : Gram K d} {S : Set (Vec K d)} {b B : ℕ}
    (h : Bounded G S b) (hle : b ≤ B) : Bounded G S B := by
  obtain ⟨e,t,D,E,C,hb,h⟩ := h
  exact ⟨e,t,D,E,C,hb.trans hle,h⟩

namespace Ultra

theorem transfer_union (E : Fin e → ℕ → Vec ℚ d) (C : Fin t → Chart Seq d) :
    unionOf (fun i => vec (E i)) (fun i => up (C i)) =
    internal (fun j => unionOf (fun i => E i j) (fun i => down (C i) j)) := by
  apply Set.ext
  rw [vec_surj.forall]
  intro x
  rw [mem_internal]
  simp only [unionOf,mem_setOf_eq,Ultrafilter.eventually_or,eventually_exists_fin,
    transfer_points,vec_eq]

theorem specialize (maz : Mazur17) (G : ℕ → Gram ℚ d) (S : ℕ → Set (Vec ℚ d))
    (h : Completion (matrix G) (internal S)) :
    ∃ B, ∀ᶠ j in U, Bounded (G j) (S j) B := by
  obtain ⟨e,t,E,C,hg,hs,hc⟩ := h
  choose E' he using fun i => vec_surj (E i)
  choose C' hC using fun i => Chart.baseChange_surjective lim_surj (C i)
  have he' : (fun i => vec (E' i)) = E := funext he
  have hc' : (fun i => up (C' i)) = C := funext hC
  rw [← he', ← hc', transfer_union] at hs hc
  rw [← hc'] at hg
  have hgood := eventually_all.mpr fun i => transfer_good (C' i) maz (hg i)
  choose b hb using fun i => fixed_degree (C' i)
  let D := Finset.univ.sup b
  refine ⟨e + t + 3 * D * t, ?_⟩
  filter_upwards [hgood, (subset_internal _ _).mp hs, (compatible _ _).mp hc]
    with j hj hs' hcj
  refine ⟨e,t,D,_,_,le_rfl,fun i => ⟨hj i,?_⟩,hs',hcj⟩
  have hi : b i ≤ D := Finset.le_sup (f := b) (Finset.mem_univ i)
  exact ⟨(hb i j).1.trans hi, fun k =>
    ⟨((hb i j).2 k).1.trans hi,((hb i j).2 k).2.trans hi⟩⟩

def Nonuniform (d : ℕ) : Prop :=
  ∀ (G : Gram F d) (S : Set (Vec F d)), Positive G → Compatible G S → Completion G S

theorem uniform (maz : Mazur17) (h : Nonuniform d) :
    ∃ b, ∀ (G : Gram ℚ d) (S : Set (Vec ℚ d)), Positive G → Compatible G S →
      Bounded G S b := by
  by_contra! bad
  choose G S hp hc hb using bad
  have hF := h (matrix G) (internal S) (positive G hp)
    ((compatible G S).mpr (.of_forall hc))
  obtain ⟨B,hB⟩ := specialize maz G S hF
  have hunb : ∀ᶠ j in U, B ≤ j := (eventually_ge_atTop B).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨j,hj,hle⟩ := (hB.and hunb).exists
  exact hb j (hj.mono hle)

theorem uniform_upto (maz : Mazur17) (h : ∀ d ≤ n, Nonuniform d) :
    ∃ B, ∀ d ≤ n, ∀ (G : Gram ℚ d) (S : Set (Vec ℚ d)), Positive G → Compatible G S →
      Bounded G S B := by
  choose b hb using fun i : Fin (n+1) => uniform maz (h i (Nat.le_of_lt_succ i.isLt))
  refine ⟨Finset.univ.sup b, fun d hd G S hp hc => ?_⟩
  let i : Fin (n+1) := ⟨d,Nat.lt_succ_of_le hd⟩
  exact (hb i G S hp hc).mono (Finset.le_sup (f := b) (Finset.mem_univ i))

end Ultra

def ArithmeticStructure (n B : ℕ) : Prop :=
  ∀ S : Set (Space n), RationalDistances S → S.Nonempty →
    ∃ d ≤ n, ∃ A : Frame n d, A.Adapted S ∧ Bounded A.G (A.point ⁻¹' S) B

/-- An explicit version of the reduction in the proof of Theorem 1.2.
The empty set has the empty presentation. A singleton uses d = 0. -/
theorem arithmetic_structure (maz : Mazur17) (h : ∀ d ≤ n, Ultra.Nonuniform d) :
    ∃ B, ArithmeticStructure n B := by
  obtain ⟨B,hB⟩ := Ultra.uniform_upto maz h
  refine ⟨B,fun S hs hne => ?_⟩
  obtain ⟨d,hd,A,ha,hc,-⟩ := coordinates hs hne
  exact ⟨d,hd,A,ha,hB d hd _ _ A.positive hc⟩

def Extension (n B : ℕ) : Prop :=
  ∀ S : Set (Space n), RationalDistances S → S.Finite → B < S.ncard →
    ∃ T : Set (Space n), S ⊆ T ∧ T.Infinite ∧ RationalDistances T ∧
      affineSpan ℝ T = affineSpan ℝ S

theorem extension_of_structure {B : ℕ} (h : ArithmeticStructure n B) : Extension n B := by
  intro S hs _ hbig
  have hne : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨d,_,A,ha,e,t,D,E,C,hcost,hg,hsub,hc⟩ := h S hs hne
  have hST : S ⊆ A.point '' unionOf E C := by
    intro x hx
    obtain ⟨u,rfl⟩ := ha.2.2 hx
    exact ⟨u,hsub hx,rfl⟩
  refine ⟨_,hST,?_,(A.lift_compatible _).mpr hc,A.span_eq ha hST⟩
  by_cases ht : 0 < t
  · let i : Fin t := ⟨0,ht⟩
    have hinf := (C i).infinite_points (hg i).1
    have hinc : (C i).points ⊆ unionOf E C := fun _ hx => Or.inr ⟨i,hx⟩
    exact Set.Infinite.image A.injective.injOn (hinf.mono hinc)
  have hfin : S ⊆ (A.point ∘ E) '' Set.univ := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := hST hx
    rcases hu with ⟨i,rfl⟩ | ⟨i,_⟩
    · exact ⟨i,mem_univ _,rfl⟩
    · exact (ht (Nat.zero_lt_of_lt i.isLt)).elim
  have hle := (Set.ncard_le_ncard hfin (finite_univ.image _)).trans
    (Set.ncard_image_le finite_univ)
  simp at hle
  omega

theorem infinite_extension (maz : Mazur17) (h : ∀ d ≤ n, Ultra.Nonuniform d) :
    ∃ B, Extension n B := by
  obtain ⟨B,hB⟩ := arithmetic_structure maz h
  exact ⟨B,extension_of_structure hB⟩


end RDS
