import RationalDistance.LangDescent
import RationalDistance.LowGenus
import RationalDistance.RealEquations
import RationalDistance.SquareDescent

/-! Theorems 1.1 and 1.2 with their common arithmetic and geometric inputs.
All inputs are listed separately so the proof boundary is visible. -/
noncomputable section
namespace RDS
open Ultra Canonical Chord

variable {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Field L]
    [Algebra K L] [IsAlgClosed L] [CharZero L] {d : ℕ} {S : Set (Vec K d)}

theorem completion_of_nondensity
    (sm : GenericSmooth K) (tc : TangentCotangent K) (curves : LowGenus K)
    (form : FormalSmooth K L) (resol : ResolutionFacts K L) (bc : GroundChange K)
    (bl : AffineBL (gt K)) {G : Gram K d} (hg : Positive G) (hc : Compatible G S) :
    Completion G S :=
  curves.complete sm tc bl hc (distance_dimension sm form resol bc hg bl hc)

namespace Synthesis
variable (sm : GenericSmooth F) (tc : TangentCotangent F) (curves : LowGenus F)
    (form : FormalSmooth F (AlgebraicClosure F))
    (resol : ResolutionFacts F (AlgebraicClosure F)) (bc : GroundChange F)
    (fp : ComplexFiberedPower) (lm : LangMap) (maz : Mazur17) (bl : BombieriLang)

include sm tc curves form resol bc fp lm bl in
theorem nonuniform (d : ℕ) : Nonuniform d :=
  fun _ _ hg hc => completion_of_nondensity sm tc curves form resol bc
    (lang_lemma_5_1 fp lm bc bl) hg hc

include sm tc curves form resol bc fp lm maz bl

theorem theorem_1_2 (n : ℕ) : ∃ b, ArithmeticStructure n b :=
  arithmetic_structure maz fun d _ => nonuniform sm tc curves form resol bc fp lm bl d

theorem theorem_1_1 (n : ℕ) (hn : 0 < n) : MainConclusion n := by
  obtain ⟨b,hb⟩ := theorem_1_2 sm tc curves form resol bc fp lm maz bl n
  exact main_of_arithmetic hn hb

theorem both (n : ℕ) (hn : 0 < n) :
    ∃ b B, ArithmeticStructure n b ∧ CurveCover n B ∧ EquationCover n B ∧ Extension n B := by
  obtain ⟨b,hb⟩ := theorem_1_2 sm tc curves form resol bc fp lm maz bl n
  obtain ⟨B,hc,he⟩ := main_of_arithmetic hn hb
  exact ⟨b,B,hb,hc,hc.equations,he⟩

omit bl in
theorem from_strong (strong : StrongChart) (n : ℕ) (hn : 0 < n) :
    ∃ b B, ArithmeticStructure n b ∧ CurveCover n B ∧ EquationCover n B ∧ Extension n B :=
  both sm tc curves form resol bc fp lm maz (weak_of_strong strong) n hn

end Synthesis
end RDS
