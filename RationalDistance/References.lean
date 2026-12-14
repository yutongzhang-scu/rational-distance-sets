import RationalDistance.Synthesis
import RationalDistance.SmoothInput
import RationalDistance.CartierInput

/-! The checked entry points. Each mathematical input is an explicit argument.
The optional file WithExternal.lean supplies the literature inputs separately.
See docs/ASSUMPTIONS.md for the mathematical translations. -/
noncomputable section
namespace RDS.References
open Chord Canonical Ultra

/-- Curves are specified by a geometrically integral affine model and a
smooth rational point. Its function field has a rational place. -/
def OnPointedCurves (K : Type) [Field K]
    (P : ∀ (E : Type) [Field E] [Algebra K E], Prop) : Prop :=
  ∀ (d : ℕ) (I : Ideal (Poly K d)) (_hi : I.IsPrime),
    GeomPrime I → Algebra.trdeg K (Poly K d ⧸ I) = 1 →
      ∀ p, SmoothAt I p 1 → P (FractionRing (Poly K d ⧸ I))

def Classification (K : Type) [Field K] : Prop :=
  OnPointedCurves K fun E _ _ => genusClass K E ≤ 1 → Nonempty (StandardGenerators K E)

def LineAction (K : Type) [Field K] : Prop :=
  OnPointedCurves K fun E _ _ => genusClass K E = 0 → Nonempty (RationalAut K E)

def EllipticAction (K : Type) [Field K] : Prop :=
  OnPointedCurves K fun E _ _ => genusClass K E = 1 → Nonempty (GenusOneAut K E)

theorem low_genus {K : Type} [Field K] (cl : Classification K)
    (line : LineAction K) (ell : EllipticAction K) : LowGenus K where
  classification := by
    intro d I hi hgi hd p hp
    exact ⟨cl d I hi hgi hd p hp, line d I hi hgi hd p hp, ell d I hi hgi hd p hp⟩

/-- A weak consequence of Mazur's torsion theorem for nonsingular
short Weierstrass equations over the rationals. -/
def MazurBound : Prop :=
  ∀ a b : ℚ, 4*a^3 + 27*b^2 ≠ 0 →
    let S := {z : ℚ × ℚ | z.2^2 = z.1^3 + a*z.1 + b}
    S.Finite → S.ncard ≤ 16

theorem mazur17 (maz : MazurBound) : Mazur17 := by
  intro a b h p hp he hf
  have hle := maz a b h hf
  have hsub : Set.range p ⊆ {z : ℚ × ℚ | z.2^2 = z.1^3 + a*z.1 + b} := by
    rintro _ ⟨i,rfl⟩
    exact he i
  have hn := (Set.ncard_le_ncard hsub hf).trans hle
  rw [Set.ncard_range_of_injective hp, Nat.card_fin] at hn
  omega

variable (sm : GenericSmooth F) (tc : TangentCotangent F)
    (cl : Classification F) (line : LineAction F) (ell : EllipticAction F)
    (form : FormalCoordinates F (AlgebraicClosure F))
    (cal : ProjectiveCalculus F (AlgebraicClosure F))
    (bc : GroundChange F) (fp : ComplexFiberedPower) (lm : LangMap)
    (maz : MazurBound) (bl : BombieriLang)

include sm tc cl line ell form cal bc fp lm maz bl

theorem theorem_1_2 (n : ℕ) : ∃ b, ArithmeticStructure n b :=
  Synthesis.theorem_1_2 sm tc (low_genus cl line ell) form.formal cal.resolution
    bc fp lm (mazur17 maz) bl n

theorem theorem_1_1 (n : ℕ) (hn : 0 < n) : MainConclusion n :=
  Synthesis.theorem_1_1 sm tc (low_genus cl line ell) form.formal cal.resolution
    bc fp lm (mazur17 maz) bl n hn

theorem both (n : ℕ) (hn : 0 < n) :
    ∃ b B, ArithmeticStructure n b ∧ CurveCover n B ∧ EquationCover n B ∧ Extension n B :=
  Synthesis.both sm tc (low_genus cl line ell) form.formal cal.resolution
    bc fp lm (mazur17 maz) bl n hn

omit bl in
theorem from_strong (strong : StrongChart) (n : ℕ) (hn : 0 < n) :
    ∃ b B, ArithmeticStructure n b ∧ CurveCover n B ∧ EquationCover n B ∧ Extension n B :=
  both sm tc cl line ell form cal bc fp lm maz (weak_of_strong strong) n hn

end RDS.References
