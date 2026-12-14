import RationalDistance.Geometry
import RationalDistance.RealEquations
import RationalDistance.Exceptional
import RationalDistance.Spread
import RationalDistance.CurveModels
import RationalDistance.SquareDescent

/-! An alternative argument using the original spread and moving-family interfaces.
The primary proofs are in References.lean and Statements.lean. -/
noncomputable section
namespace RDS.Alternative
open Ultra Canonical

theorem nonuniform_of_geometry {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (geo : Chord.GraphGeometry K) (bc : GroundChange K) (ct : CurveModels (genus K))
    (bl : AffineBL (gt K)) {d : ℕ} {G : Gram K d} (hp : Positive G)
    {S : Set (Vec K d)} (hc : Compatible G S) : Completion G S :=
  proposition_4_2 ct.theory (bl.finiteness (genus_criterion K)) hc
    (Chord.dimension_bound (Chord.resolve geo bc) bl hp hc)

variable {A : SpreadLanguage}
    (geo : Chord.GraphGeometry F) (bc : GroundChange F) (ct : CurveModels (genus F))
    (sp : DescentFacts A (gt F) target) (abr : Abramovich A) (maz : Mazur17)
    (bl : BombieriLang)

include geo bc ct sp abr bl in
theorem paper_nonuniform (d : ℕ) : Nonuniform d :=
  fun _ _ hp hc => nonuniform_of_geometry geo bc ct (lemma_5_1 sp.spreadFacts abr bl) hp hc

include geo bc ct sp abr maz bl

theorem theorem_1_2 (n : ℕ) : ∃ b, ArithmeticStructure n b :=
  arithmetic_structure maz fun d _ => paper_nonuniform geo bc ct sp abr bl d

theorem theorem_1_1 (n : ℕ) (hn : 0 < n) : MainConclusion n := by
  obtain ⟨b,h⟩ := theorem_1_2 geo bc ct sp abr maz bl n
  exact main_of_arithmetic hn h

theorem paper (n : ℕ) (hn : 0 < n) :
    ∃ b B, ArithmeticStructure n b ∧ CurveCover n B ∧ Extension n B := by
  obtain ⟨b,h⟩ := theorem_1_2 geo bc ct sp abr maz bl n
  obtain ⟨B,hB⟩ := main_of_arithmetic hn h
  exact ⟨b,B,h,hB⟩

theorem paper_equations (n : ℕ) (hn : 0 < n) :
    ∃ b B, ArithmeticStructure n b ∧ EquationCover n B ∧ Extension n B := by
  obtain ⟨b,B,hb,hc,he⟩ := paper geo bc ct sp abr maz bl n hn
  exact ⟨b,B,hb,hc.equations,he⟩

omit bl in
theorem paper_of_strong_chart (strong : StrongChart) (n : ℕ) (hn : 0 < n) :
    ∃ b B, ArithmeticStructure n b ∧ CurveCover n B ∧ Extension n B :=
  paper geo bc ct sp abr maz (weak_of_strong strong) n hn

end RDS.Alternative

