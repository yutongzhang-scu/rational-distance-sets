import RationalDistance.ModelTransport
import RationalDistance.Exceptional

/-! Lemma 5.1 via the Lang map. The two external theorems are geometric
statements about varieties in characteristic zero. No hypothesis below
mentions the ultrapower or a dense set of points. -/
noncomputable section
namespace RDS.Ultra
open Canonical MvPolynomial

/-- Birational affine form of the complex fibered power theorem, restricted
to families defined over ℚ. A generic parameter over ℚ is realized in ℂ.
The generic fiber is allowed to be singular, since resolution and passing
to an open in the base do not affect the horizontal function field. -/
def ComplexFiberedPower : Prop :=
  ∀ (b d : ℕ) (a : Vec ℂ b) (I : Ideal (Poly ℂ d)), ModelOverQ a I →
    GeomPrime I → gt ℂ d I →
    ∃ r : ℕ, 0 < r ∧ ∀ T : Ideal (Poly ℚ (b+r*d)), T.IsPrime → GeomPrime T →
      Horizontal a I r T → MapsToGT (Ideal.map (MvPolynomial.map (algebraMap ℚ ℂ)) T)

/-- Positive Lang dimension descends to the field of definition. This is
the positive-dimensional consequence of the universal property in
Abramovich, Lang maps and Harris's conjecture, Theorem 1.1. -/
def LangMap : Prop :=
  ∀ (n : ℕ) (T : Ideal (Poly ℚ n)), T.IsPrime → GeomPrime T →
    MapsToGT (Ideal.map (MvPolynomial.map (algebraMap ℚ ℂ)) T) → MapsToGT T

theorem rational_horizontal (fp : ComplexFiberedPower) (lm : LangMap)
    (bc : GroundChange F) {d : ℕ} {S : Set (Vec F d)} (hs : PrimeEquations S)
    (hg : gt F d (equations S)) :
    ∃ b r : ℕ, 0 < r ∧ ∃ a : Vec F b, MapsToGT (rationalIdeal (cylinder a S r)) := by
  obtain ⟨b,a,⟨M⟩⟩ := model_over_Q hs
  have ht := transfer_gt intoComplex bc _ hs.geometric hg
  have hi : GeomPrime (Ideal.map (MvPolynomial.map intoComplex) (equations S)) := by
    rw [equations_map]
    exact (prime_base_change _ hs).geometric
  obtain ⟨r,hr,h⟩ := fp _ _ _ _ (M.transport intoComplex) hi ht
  have hT := prime_cylinder a hs r
  have hp := rational_prime hT
  have he := geometric_rational hT
  exact ⟨b,r,hr,a,lm _ _ hp he (h _ hp he (horizontal_transport intoComplex a S r))⟩

/-- Weak non-density over number fields suffices. The proof only needs
its ℚ case, since both the base and the Lang map are defined over ℚ. -/
theorem lang_lemma_5_1 (fp : ComplexFiberedPower) (lm : LangMap)
    (bc : GroundChange F) (bl : BombieriLang) : AffineBL (gt F) := by
  intro d S _ hs hg
  obtain ⟨b,r,_,a,h⟩ := rational_horizontal fp lm bc hs hg
  have hp := rational_prime (prime_cylinder a hs r)
  rw [← rational_density] at h hp
  exact no_rational_map bl (prime_of_equations hp) h

end RDS.Ultra
