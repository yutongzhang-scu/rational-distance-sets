import RationalDistance.Uniform

/-! # Main theorem in a chart-level presentation

This file connects the arithmetic chart output to the original real affine
space. The remaining conversion from these parameterized images to their
projective closures is recorded separately in the project scope notes.
-/

noncomputable section
open Set
namespace RDS

variable {n d : ℕ}

namespace Frame

/-- The same affine frame evaluated at real coordinates. -/
def realPoint (A : Frame n d) (x : Vec ℝ d) : Space n :=
  (∑ i, x i • A.v i) + A.origin

/-- Rational coordinate points agree with their real scalar extensions. -/
lemma realPoint_cast (A : Frame n d) (x : Vec ℚ d) :
    A.realPoint (fun i => (x i : ℝ)) = A.point x := by
  rfl

end Frame

namespace Chart

/-- A rational chart viewed over the real numbers. -/
def toReal (C : Chart ℚ d) : Chart ℝ d :=
  C.baseChange (Rat.castHom ℝ)

private def castVec (x : Vec ℚ d) : Vec ℝ d := fun i => (x i : ℝ)

private def castPair (p : ℚ × ℚ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

private lemma eval_map_rat (P : Polynomial ℚ) (x : ℚ) :
    (P.map (Rat.castHom ℝ)).eval (x : ℝ) = ((P.eval x : ℚ) : ℝ) := by
  rw [Polynomial.eval_map]
  change P.eval₂ (Rat.castHom ℝ) ((Rat.castHom ℝ) x) = _
  rw [Polynomial.eval₂_at_apply]
  simp

lemma value_cast (C : Chart ℚ d) (p : ℚ × ℚ) :
    (C.toReal).value (castPair p) = castVec (C.value p) := by
  funext i
  change (((C.left i).map (Rat.castHom ℝ)).eval (p.1 : ℝ) +
      (p.2 : ℝ) * ((C.right i).map (Rat.castHom ℝ)).eval (p.1 : ℝ)) /
      ((C.den).map (Rat.castHom ℝ)).eval (p.1 : ℝ) =
    (((C.left i).eval p.1 + p.2 * (C.right i).eval p.1) /
      C.den.eval p.1 : ℚ)
  rw [eval_map_rat, eval_map_rat, eval_map_rat]
  norm_cast

lemma point_cast (C : Chart ℚ d) {x : Vec ℚ d} (hx : x ∈ C.points) :
    castVec x ∈ (C.toReal).points := by
  obtain ⟨p, hp, rfl⟩ := hx
  refine ⟨castPair p, ?_, ?_⟩
  · change (C.toReal).source (castPair p) ∧
      (C.toReal).den.eval (castPair p).1 ≠ 0
    constructor
    · have hsrc := hp.1
      cases hc : C.cubic
      · have hr : p.2 = 0 := by simpa [source, hc] using hp.1
        have hreal : (p.2 : ℝ) = 0 := by exact_mod_cast hr
        change (if C.cubic = true then
          (p.2 : ℝ) ^ 2 = (p.1 : ℝ) ^ 3 + (C.a : ℝ) * p.1 + C.b
          else (p.2 : ℝ) = 0)
        simpa [hc] using hreal
      · have hr : p.2 ^ 2 = p.1 ^ 3 + C.a * p.1 + C.b := by
          simpa [source, hc] using hp.1
        have hreal : (p.2 : ℝ) ^ 2 = (p.1 : ℝ) ^ 3 + (C.a : ℝ) * p.1 + C.b := by
          exact_mod_cast hr
        change (if C.cubic = true then
          (p.2 : ℝ) ^ 2 = (p.1 : ℝ) ^ 3 + (C.a : ℝ) * p.1 + C.b
          else (p.2 : ℝ) = 0)
        simpa [hc] using hreal
    · dsimp [toReal, baseChange, castPair]
      change Polynomial.eval (p.1 : ℝ) (C.den.map (Rat.castHom ℝ)) ≠ 0
      rw [eval_map_rat]
      exact_mod_cast hp.2
  · exact value_cast C p

end Chart

def finiteRealImages (A : Frame n d) (e : ℕ)
    (E : Fin e → Vec ℚ d) : Set (Space n) :=
  Set.range (fun i : Fin e => A.realPoint (Chart.castVec (E i)))

def realChartImages (A : Frame n d) {t : ℕ}
    (C : Fin t → Chart ℚ d) : Set (Space n) :=
  {x | ∃ i, x ∈ A.realPoint '' (C i).toReal.points}

def realChartUnion (A : Frame n d) {e t : ℕ}
    (E : Fin e → Vec ℚ d) (C : Fin t → Chart ℚ d) : Set (Space n) :=
  finiteRealImages A e E ∪ realChartImages A C

private lemma finiteRealImages_mem (A : Frame n d) {e : ℕ}
    (E : Fin e → Vec ℚ d) {i : Fin e} :
    A.realPoint (Chart.castVec (E i)) ∈ finiteRealImages A e E :=
  ⟨i, rfl⟩

private lemma realChartImages_mem (A : Frame n d) {t : ℕ}
    (C : Fin t → Chart ℚ d) {i : Fin t} {z : Vec ℚ d}
    (hz : z ∈ (C i).points) :
    A.realPoint (Chart.castVec z) ∈ realChartImages A C := by
  refine ⟨i, ?_⟩
  exact ⟨Chart.castVec z, (C i).point_cast hz, rfl⟩

/--
The real-space covering conclusion supplied by the arithmetic structure
theorem. Each curve piece is presented by the real extension of a rational
line or smooth short-Weierstrass chart. The numerical budget is the paper's
chart-level bound `e + t + 3 * D * t`.
-/
theorem real_chart_cover_of_arithmetic_structure {B : ℕ}
    (hstructure : ArithmeticStructure n B) :
    ∀ (S : Set (Space n)), RationalDistances S → S.Nonempty →
      ∃ (d : ℕ) (A : Frame n d) (e t D : ℕ)
        (E : Fin e → Vec ℚ d) (C : Fin t → Chart ℚ d),
        e + t + 3 * D * t ≤ B ∧
        (∀ i, (C i).good ∧ (C i).degreeLE D) ∧
        S ⊆ realChartUnion A E C := by
  intro S hdist hne
  obtain ⟨d, hd, A, hA, hbounded⟩ := hstructure S hdist hne
  obtain ⟨e, t, D, E, C, hcost, hcurves, hsub, hcompat⟩ := hbounded
  refine ⟨d, A, e, t, D, E, C, hcost, hcurves, ?_⟩
  intro x hx
  obtain ⟨v, hvx⟩ := hA.2.2 hx
  have hvpre : v ∈ A.point ⁻¹' S := by
    change A.point v ∈ S
    simpa [hvx] using hx
  have hcover := hsub hvpre
  change v ∈ unionOf E C at hcover
  rcases hcover with hE | hC
  · obtain ⟨i, hi⟩ := hE
    rw [← hvx, ← hi, ← Frame.realPoint_cast A (E i)]
    exact Or.inl (finiteRealImages_mem A E)
  · obtain ⟨i, hi⟩ := hC
    rw [← hvx, ← Frame.realPoint_cast A v]
    exact Or.inr (realChartImages_mem A C (i := i) (z := v) hi)

/-- The chart cover also includes the empty set. A singleton supplies a frame
for the vacuous empty-set presentation. -/
theorem real_chart_cover_of_arithmetic_structure_all {B : ℕ}
    (hstructure : ArithmeticStructure n B) :
    ∀ (S : Set (Space n)), RationalDistances S →
      ∃ (d : ℕ) (A : Frame n d) (e t D : ℕ)
        (E : Fin e → Vec ℚ d) (C : Fin t → Chart ℚ d),
        e + t + 3 * D * t ≤ B ∧
        (∀ i, (C i).good ∧ (C i).degreeLE D) ∧
        S ⊆ realChartUnion A E C := by
  intro S hdist
  by_cases hne : S.Nonempty
  · exact (real_chart_cover_of_arithmetic_structure hstructure) S hdist hne
  · let S0 : Set (Space n) := {0}
    have hdist0 : RationalDistances S0 := by
      intro x hx y hy
      have hx0 : x = 0 := by simpa [S0] using hx
      have hy0 : y = 0 := by simpa [S0] using hy
      subst x
      subst y
      exact ⟨0, by simp⟩
    obtain ⟨d, _, A, _, _, _⟩ := coordinates hdist0 (by simp [S0])
    refine ⟨d, A, 0, 0, 0, Fin.elim0, Fin.elim0, by omega, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro x hx
      exact hne ⟨x, hx⟩ |>.elim


end RDS

