import RationalDistance.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Section 5 example

The rational parametrization of the unit circle from the paper has rational
squared distances.  We formalize this in the quadratic-form language used by
the arithmetic part of the development.
-/

noncomputable section
namespace RDS

def circleX (t : ℚ) : ℚ := (1 - 6 * t ^ 2 + t ^ 4) / (1 + t ^ 2) ^ 2

def circleY (t : ℚ) : ℚ := 4 * t * (1 - t ^ 2) / (1 + t ^ 2) ^ 2

def circlePoint (t : ℚ) : Vec ℚ 2 :=
  fun i => if i = 0 then circleX t else circleY t

lemma circlePoint_zero (t : ℚ) : circlePoint t 0 = circleX t := by
  simp [circlePoint]

lemma circlePoint_one (t : ℚ) : circlePoint t 1 = circleY t := by
  simp [circlePoint]

theorem circlePoint_on_unit_circle (t : ℚ) :
    circlePoint t 0 ^ 2 + circlePoint t 1 ^ 2 = 1 := by
  rw [circlePoint_zero, circlePoint_one]
  have ht : (1 + t ^ 2 : ℚ) ≠ 0 := by positivity
  unfold circleX circleY
  field_simp
  ; ring

theorem circle_squared_distance (s t : ℚ) :
    (circleX s - circleX t) ^ 2 + (circleY s - circleY t) ^ 2 =
      (4 * (s - t) * (1 + s * t) / ((1 + s ^ 2) * (1 + t ^ 2))) ^ 2 := by
  have hs : (1 + s ^ 2 : ℚ) ≠ 0 := by positivity
  have ht : (1 + t ^ 2 : ℚ) ≠ 0 := by positivity
  unfold circleX circleY
  field_simp
  ; ring

/-- The parametrization identifies exactly the two parameters related by
`t ↦ -1/t` (with the zero parameter having a singleton fiber). -/
theorem circlePoint_eq_iff (s t : ℚ) :
    circlePoint s = circlePoint t ↔ s = t ∨ s * t = -1 := by
  constructor
  · intro h
    have h0 : circleX s - circleX t = 0 := by
      have hh := congrFun h 0
      simpa [circlePoint_zero] using sub_eq_zero.mpr hh
    have h1 : circleY s - circleY t = 0 := by
      have hh := congrFun h 1
      simpa [circlePoint_one] using sub_eq_zero.mpr hh
    have hzero :
        (circleX s - circleX t) ^ 2 + (circleY s - circleY t) ^ 2 = 0 := by
      rw [h0, h1]
      ring
    have hformula := circle_squared_distance s t
    rw [hzero] at hformula
    have hquot :
        4 * (s - t) * (1 + s * t) / ((1 + s ^ 2) * (1 + t ^ 2)) = 0 :=
      (sq_eq_zero_iff).mp hformula.symm
    have hden : (1 + s ^ 2 : ℚ) * (1 + t ^ 2) ≠ 0 :=
      mul_ne_zero (by positivity) (by positivity)
    have hnum : 4 * (s - t) * (1 + s * t) = 0 := by
      exact (div_eq_zero_iff).mp hquot |>.resolve_right hden
    have hprod : (s - t) * (1 + s * t) = 0 := by
      have hh : 4 * ((s - t) * (1 + s * t)) = 0 := by nlinarith [hnum]
      exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
    rcases mul_eq_zero.mp hprod with hs | ht
    · exact Or.inl (sub_eq_zero.mp hs)
    · right
      nlinarith
  · rintro (rfl | hst)
    · rfl
    · have hst' : 1 + s * t = 0 := by linarith
      have hquot :
          4 * (s - t) * (1 + s * t) / ((1 + s ^ 2) * (1 + t ^ 2)) = 0 := by
        rw [hst']
        simp
      have hsum := circle_squared_distance s t
      rw [hquot] at hsum
      have h0 : circleX s - circleX t = 0 := by nlinarith [sq_nonneg (circleY s - circleY t)]
      have h1 : circleY s - circleY t = 0 := by nlinarith [sq_nonneg (circleX s - circleX t)]
      ext i
      fin_cases i
      · exact sub_eq_zero.mp h0
      · exact sub_eq_zero.mp h1

/-- Each point of the image has at most two rational parameters. -/
theorem circlePoint_fiber_eq (t : ℚ) :
    {s : ℚ | circlePoint s = circlePoint t} = {s | s = t ∨ s * t = -1} := by
  ext s
  exact circlePoint_eq_iff s t

/-- The two parameters in the paper's involution are distinct over `ℚ`. -/
theorem circlePoint_neg_inv_ne (t : ℚ) (ht : t ≠ 0) : -1 / t ≠ t := by
  intro h
  have hsquare : t ^ 2 = -1 := by
    have := congrArg (fun x : ℚ => x * t) h
    field_simp [ht] at this
    nlinarith
  have : 0 ≤ t ^ 2 := sq_nonneg t
  linarith
/-- Away from the exceptional parameter zero, every image point has exactly
two rational parameters, paired by the involution `t ↦ -1/t`. -/
theorem circlePoint_fiber_ncard (t : ℚ) (ht : t ≠ 0) :
    Set.ncard {s : ℚ | circlePoint s = circlePoint t} = 2 := by
  rw [circlePoint_fiber_eq]
  have hset : {s : ℚ | s = t ∨ s * t = -1} = {t, -1 / t} := by
    ext s
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | hst)
      · simp
      · right
        have h : s = -1 / t := by
          field_simp [ht]
          nlinarith
        exact h
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · right
        field_simp [ht]
  rw [hset]
  have hne : t ≠ -1 / t := (circlePoint_neg_inv_ne t ht).symm
  simp [hne]

/-- On nonnegative parameters the circle parametrization is injective. -/
theorem circlePoint_injective_nonneg {s t : ℚ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : circlePoint s = circlePoint t) : s = t := by
  rcases (circlePoint_eq_iff s t).mp h with heq | hmul
  · exact heq
  · have : 0 ≤ s * t := mul_nonneg hs ht
    linarith


def circleGram : Gram ℚ 2 := fun i j => if i = j then 1 else 0

lemma quad_circleGram (x : Vec ℚ 2) :
    quad circleGram x = x 0 ^ 2 + x 1 ^ 2 := by
  simp [quad, circleGram, dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
  ring

theorem circle_compatible : Compatible circleGram (Set.range circlePoint) := by
  intro x hx y hy
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := hy
  refine ⟨4 * (s - t) * (1 + s * t) / ((1 + s ^ 2) * (1 + t ^ 2)), ?_⟩
  rw [quad_circleGram]
  simpa [circlePoint_zero, circlePoint_one] using circle_squared_distance s t

/-- The circle parametrization is generically two-to-one: the parameters
`t` and `-1/t` have the same image whenever `t` is nonzero. This records the
non-birationality observation at the end of the paper's example. -/
theorem circlePoint_invariant_under_neg_inv (t : ℚ) (ht : t ≠ 0) :
    circlePoint t = circlePoint (-1 / t) := by
  ext i
  fin_cases i
  · simp [circlePoint, circleX]
    field_simp
    ; ring
  · simp [circlePoint, circleY]
    field_simp
    ; ring

end RDS

