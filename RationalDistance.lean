import RationalDistance.Consequences
import RationalDistance.Paper
import RationalDistance.CircleChart
import RationalDistance.Examples
import RationalDistance.JointOpen

/-! Main library. No external theorem is postulated in this import.
See RDS.References for the individual literature hypotheses. -/

namespace RDS
open Ultra Canonical Chord
variable (sm : GenericSmooth F) (tc : TangentCotangent F)
    (cl : References.Classification F) (line : References.LineAction F)
    (ell : References.EllipticAction F)
    (form : FormalCoordinates F (AlgebraicClosure F))
    (cal : ProjectiveCalculus F (AlgebraicClosure F))
    (bc : GroundChange F) (fp : ComplexFiberedPower) (lm : LangMap)
    (maz : References.MazurBound) (bl : BombieriLang)
include sm tc cl line ell form cal bc fp lm maz bl

/-- Joint statement of Theorems 1.1 and 1.2, the real equation form,
and the complex dimension bound. -/
theorem paper (n : ℕ) (hn : 0 < n) :
    ∃ b B, ArithmeticStructure n b ∧ Presentation n b ∧ CurveCover n B ∧
      EquationCover n B ∧ Extension n B ∧
      ∀ S : Set (Space n), RationalDistances S →
        Algebra.trdeg ℂ (CoordRing (zar ((complexify ∘ coord) '' S))) ≤ 1 := by
  obtain ⟨b,B,ha,hc,hq,he⟩ := References.both sm tc cl line ell form cal bc fp lm maz bl n hn
  exact ⟨b,B,ha,ha.presentation,hc,hq,he,hc.closure_dimension⟩

end RDS
