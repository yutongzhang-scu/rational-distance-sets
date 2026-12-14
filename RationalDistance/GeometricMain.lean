import RationalDistance.CurveClosure

/-! The geometric conclusion in terms of complex equations, Hilbert bounds
and a low-genus domination certificate. -/

noncomputable section
open Polynomial Set
namespace RDS
variable {n B : ℕ}

def through (x : Vec ℝ n) : Chart ℝ n where
  cubic := false
  a := 0
  b := 0
  den := 1
  left := fun i => Polynomial.X + Polynomial.C (x i)
  right := fun _ => 0

lemma through_properties (hn : 0 < n) (x : Vec ℝ n) :
    (through x).good ∧ (through x).degreeLE 1 ∧ x ∈ (through x).points := by
  let p : ℝ → Vec ℝ n := fun t i => t + x i
  have hi : Function.Injective p := fun _ _ h => add_right_cancel (congrFun h ⟨0,hn⟩)
  have hm (t : ℝ) : p t ∈ (through x).points := by
    refine ⟨(t,0),by simp [Chart.domain,Chart.source,through],?_⟩
    ext i
    simp [p,Chart.value,through]
  refine ⟨Chart.good_of_infinite _ (by simp [Chart.smooth,through])
    ((Set.infinite_range_of_injective hi).mono (Set.range_subset_iff.mpr hm)),?_,?_⟩
  · refine ⟨by simp [through],fun i => ⟨?_,by simp [through]⟩⟩
    exact natDegree_add_le_of_degree_le (by simp) (by simp)
  · simpa [p] using hm 0

def CurveCover (n B : ℕ) : Prop :=
  ∀ S : Set (Space n), RationalDistances S →
    ∃ (r : ℕ) (V : Fin r → Set (Vec ℂ n)) (b : Fin r → ℕ),
      (∀ i, LowGenusCurve (V i) (b i)) ∧ (∑ i, b i) ≤ B ∧
      ∀ x ∈ S, ∃ i, complexify (coord x) ∈ V i

theorem curveCover_of_structure (hn : 0 < n) (h : ArithmeticStructure n B) :
    CurveCover n (3*B) := by
  intro S hs
  by_cases he : S.Nonempty
  · obtain ⟨d,_,A,ha,e,t,D,E,C,hb,hc,hsub,_⟩ := h S hs he
    let I := Fin e ⊕ Fin t
    let f : Fin (e+t) ≃ I := finSumFinEquiv.symm
    let U : I → Chart ℝ n := Sum.elim (fun i => through (coord (A.point (E i))))
      (fun i => A.ambient (C i))
    let a : I → ℕ := Sum.elim (fun _ => 1) (fun _ => D)
    have hu (i : I) : (U i).good ∧ (U i).degreeLE (a i) := by
      cases i with
      | inl i =>
        have hl := through_properties hn (coord (A.point (E i)))
        exact ⟨hl.1,hl.2.1⟩
      | inr i => exact A.ambient_properties (C i) (hc i).1 (hc i).2
    refine ⟨e+t,fun i => zar (complexify '' (U (f i)).points),fun i => 3*a (f i),
      fun i => (U (f i)).closure_curve (hu _).1 (hu _).2,?_,?_⟩
    · rw [Equiv.sum_comp f (fun i => 3*a i), Fintype.sum_sum_type]
      simp [a]
      nlinarith
    intro x hx
    obtain ⟨z,rfl⟩ := ha.2.2 hx
    have hm : ∃ i : I, coord (A.point z) ∈ (U i).points := by
      rcases hsub hx with ⟨i,rfl⟩ | ⟨i,hi⟩
      · exact ⟨Sum.inl i,(through_properties hn _).2.2⟩
      · exact ⟨Sum.inr i,A.ambient_mem (C i) hi⟩
    obtain ⟨i,hi⟩ := hm
    refine ⟨f.symm i,?_⟩
    simp only [f.apply_symm_apply]
    exact subset_zar _ (mem_image_of_mem complexify hi)
  · refine ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by simp,?_⟩
    exact fun x hx => (he ⟨x,hx⟩).elim

def MainConclusion (n : ℕ) := ∃ B, CurveCover n B ∧ Extension n B

theorem main_of_arithmetic (hn : 0 < n) (h : ArithmeticStructure n B) :
    MainConclusion n :=
  ⟨3*B,curveCover_of_structure hn h,fun S hs hf hb =>
    extension_of_structure h S hs hf (by omega)⟩

theorem main_one : MainConclusion 1 := main_of_arithmetic (by decide) arithmetic_structure_one

/-- An inclusion-maximal set coincides with its compatible enlargement. -/
theorem maximal_structure (h : ArithmeticStructure n B) (S : Set (Space n))
    (hs : RationalDistances S) (he : S.Nonempty)
    (hmax : ∀ T, S ⊆ T → RationalDistances T → T ⊆ S) :
    ∃ d ≤ n, ∃ (A : Frame n d) (e t D : ℕ) (E : Fin e → Vec ℚ d)
      (C : Fin t → Chart ℚ d), A.Adapted S ∧ e + t + 3*D*t ≤ B ∧
      (∀ i, (C i).good ∧ (C i).degreeLE D) ∧ S = A.point '' unionOf E C := by
  obtain ⟨d,hd,A,ha,e,t,D,E,C,hb,hg,hsub,hc⟩ := h S hs he
  have ht : S ⊆ A.point '' unionOf E C := by
    intro x hx
    obtain ⟨z,rfl⟩ := ha.2.2 hx
    exact ⟨z,hsub hx,rfl⟩
  exact ⟨d,hd,A,e,t,D,E,C,ha,hb,hg,Subset.antisymm ht
    (hmax _ ht ((A.lift_compatible _).mpr hc))⟩

end RDS
