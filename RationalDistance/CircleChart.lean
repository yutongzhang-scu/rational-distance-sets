import RationalDistance.Charts
import RationalDistance.Examples
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The paper's rational parametrization of the unit circle, represented as
an instance of the general line-chart construction. -/

noncomputable section
namespace RDS

open Polynomial Set

def circleChart : Chart ℚ 2 where
  cubic := false
  a := 0
  b := 0
  den := (1 + X ^ 2) ^ 2
  left := fun i => if i = 0 then 1 - 6 * X ^ 2 + X ^ 4 else 4 * X * (1 - X ^ 2)
  right := fun _ => 0

lemma circleChart_domain : circleChart.domain = {p : ℚ × ℚ | p.2 = 0} := by
  ext p
  simp only [Chart.domain, mem_setOf_eq, Chart.source, circleChart]
  constructor
  · intro h
    exact h.1
  · intro h
    constructor
    · exact h
    · have hpos : 0 < (1 + p.1 ^ 2 : ℚ) := by positivity
      rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact pow_ne_zero 2 (ne_of_gt hpos)

lemma circleChart_value (t : ℚ) : circleChart.value (t, 0) = circlePoint t := by
  funext i
  fin_cases i
  · simp [Chart.value, circleChart, circlePoint, circleX]
  · simp [Chart.value, circleChart, circlePoint, circleY]

theorem circleChart_points : circleChart.points = Set.range circlePoint := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases p with ⟨t,y⟩
    have hy : y = 0 := by simpa [circleChart_domain] using hp
    subst y
    exact ⟨t, (circleChart_value t).symm⟩
  · rintro ⟨t, rfl⟩
    refine ⟨(t, 0), ?_, ?_⟩
    · simp [circleChart_domain]
    exact circleChart_value t

theorem circleChart_good : circleChart.good := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp [circleChart] at h
  · refine ⟨(0, 0), ?_, (1, 0), ?_, ?_⟩
    · simp [circleChart_domain]
    · simp [circleChart_domain]
    intro h
    have h0 := congrFun h 0
    norm_num [circleChart_value, circlePoint, circleX] at h0
  · have hi : (Set.range (fun t : ℚ => (t, (0 : ℚ)))).Infinite :=
      Set.infinite_range_of_injective (fun _ _ h => congrArg Prod.fst h)
    apply hi.mono
    rintro p ⟨t, rfl⟩
    simp [circleChart_domain]

theorem circleChart_degree : circleChart.degreeLE 4 := by
  constructor
  · change ((1 + X ^ 2 : ℚ[X]) ^ 2).natDegree ≤ 4
    have hconst : (1 : ℚ[X]).natDegree ≤ 0 := by norm_num
    have hX2 : (X ^ 2 : ℚ[X]).natDegree ≤ 2 := by simp
    have hbase : (1 + X ^ 2 : ℚ[X]).natDegree ≤ 2 := by
      exact (Polynomial.natDegree_add_le_of_le hconst hX2).trans (by norm_num)
    exact (Polynomial.natDegree_pow_le_of_le 2 hbase).trans (by norm_num)
  · intro i
    fin_cases i
    · constructor
      · change (1 - 6 * X ^ 2 + X ^ 4 : ℚ[X]).natDegree ≤ 4
        have hconst : (1 : ℚ[X]).natDegree ≤ 0 := by norm_num
        have hcoef : (6 : ℚ[X]).natDegree ≤ 0 := by norm_num
        have hX2 : (X ^ 2 : ℚ[X]).natDegree ≤ 2 := by simp
        have hmul : (6 * X ^ 2 : ℚ[X]).natDegree ≤ 2 :=
          (Polynomial.natDegree_mul_le_of_le hcoef hX2).trans (by norm_num)
        have hfirst : (1 - 6 * X ^ 2 : ℚ[X]).natDegree ≤ 2 := by
          exact (Polynomial.natDegree_sub_le_of_le hconst hmul).trans (by norm_num)
        have hX4 : (X ^ 4 : ℚ[X]).natDegree ≤ 4 := by simp
        exact (Polynomial.natDegree_add_le_of_le hfirst hX4).trans (by norm_num)
      · change (0 : ℚ[X]).natDegree + 1 ≤ 4
        norm_num
    · constructor
      · change (4 * X * (1 - X ^ 2 : ℚ[X])).natDegree ≤ 4
        have hx : (X : ℚ[X]).natDegree ≤ 1 := by simp
        have hc : (4 : ℚ[X]).natDegree ≤ 0 := by norm_num
        have hcoef : (4 * X : ℚ[X]).natDegree ≤ 1 := by
          exact (Polynomial.natDegree_mul_le_of_le hc hx).trans (by norm_num)
        have hrest : (1 - X ^ 2 : ℚ[X]).natDegree ≤ 2 := by
          have hconst : (1 : ℚ[X]).natDegree ≤ 0 := by norm_num
          have hX2 : (X ^ 2 : ℚ[X]).natDegree ≤ 2 := by simp
          exact (Polynomial.natDegree_sub_le_of_le hconst hX2).trans (by norm_num)
        exact (Polynomial.natDegree_mul_le_of_le hcoef hrest).trans (by norm_num)
      · change (0 : ℚ[X]).natDegree + 1 ≤ 4
        norm_num

theorem circleChart_infinite : circleChart.points.Infinite := by
  exact Chart.infinite_points (C := circleChart) circleChart_good

end RDS
