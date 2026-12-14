import RationalDistance.GenericDominance
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The ultrapower has cardinality continuum. Identify its algebraic
closure with ℂ by the classification of uncountable algebraically closed
fields. The embedding is purely algebraic. -/
noncomputable section
namespace RDS.Ultra
open Cardinal Filter

def bits (f : ℕ → Bool) (n : ℕ) : ℚ :=
  (Encodable.encode (fun i : Fin n => f i.val) : ℕ)

theorem bits_injective : Function.Injective (fun f => lim (bits f)) := by
  intro f g h
  funext n
  have hn : ∀ᶠ j in U, n < j := (eventually_gt_atTop n).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨m,hm,he⟩ := (hn.and ((lim_eq _ _).mp h)).exists
  have hb : Encodable.encode (fun i : Fin m => f i.val) =
      Encodable.encode (fun i : Fin m => g i.val) := by
    unfold bits at he
    exact_mod_cast he
  exact congrFun (Encodable.encode_injective hb) ⟨n,hm⟩

theorem cardinal : #F = 𝔠 := by
  apply le_antisymm
  · apply (mk_le_of_surjective lim_surj).trans
    rw [mk_arrow,Cardinal.mkRat,mk_nat,lift_id,aleph0_power_aleph0]
  apply le_trans _ (mk_le_of_injective bits_injective)
  rw [mk_arrow,mk_bool,mk_nat,lift_id,lift_id,two_power_aleph0]

theorem complex_closure : Nonempty (AlgebraicClosure F ≃+* ℂ) := by
  have he : #(AlgebraicClosure F) = 𝔠 := by
    apply le_antisymm
    · apply (Algebra.IsAlgebraic.cardinalMk_le_max F (AlgebraicClosure F)).trans
      rw [cardinal,max_eq_left aleph0_lt_continuum.le]
    rw [← cardinal]
    exact mk_le_of_injective (algebraMap F (AlgebraicClosure F)).injective
  apply IsAlgClosed.ringEquiv_of_equiv_of_charZero
  · rw [he]; exact aleph0_lt_continuum
  exact Cardinal.eq.mp (he.trans Cardinal.mk_complex.symm)

def intoComplex : F →+* ℂ :=
  (Classical.choice complex_closure).toRingHom.comp (algebraMap F (AlgebraicClosure F))

end RDS.Ultra
