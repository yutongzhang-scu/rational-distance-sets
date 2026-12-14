import RationalDistance.Tower

/-! General facts about integral curves over a characteristic zero field.
All facts refer to the ideal of the affine model, independently of the
subset used to present its dense set of rational points. -/

noncomputable section
open Set MvPolynomial
namespace RDS

abbrev Genus (K : Type) [Field K] := ∀ d : ℕ, Ideal (Poly K d) → ℕ
variable {K : Type} [Field K] {d : ℕ}

/-- The finiteness assumption of §4, in contrapositive affine form. -/
def CurveFiniteness (g : Genus K) : Prop :=
  ∀ d (S : Set (Vec K d)), CurveSet S → g d (equations S) ≤ 1

/-- Fractions regular at every point of the indicated open. -/
def LocallySquare (V : Set (Vec K d)) (P : Poly K d) : Prop :=
  ∀ x ∈ V, ∃ A B : Poly K d, eval x B ≠ 0 ∧ Vanishes V (A^2 - P*B^2)

/-- Low-genus classification with a rational point and the birational
isomorphism on dense opens. Normality is stated separately. -/
structure CurveTheory (g : Genus K) : Prop where
  classify : ∀ d (S : Set (Vec K d)), CurveSet S → g d (equations S) ≤ 1 →
    ∃ C : Chart K d, C.good ∧ zar C.points = zar S ∧ (S \ C.points).Finite ∧
      ∀ P, GenericSquare C.points P → LocallySquare C.points P
  /-- Elementary abelian 2-subgroups of Aut(P¹) have order at most four. -/
  rational : ∀ d (S : Set (Vec K d)), CurveSet S → g d (equations S) = 0 →
    ∀ r, SignFamily S r → r ≤ 4
  /-- In genus one the kernel of the linear part consists of translations.
  The source is a commuting family of involutions, so the linear parts
  are ±1 and a fiber of the linear part is contained in a coset of E[2]. -/
  elliptic : ∀ d (S : Set (Vec K d)), CurveSet S → g d (equations S) = 1 →
    ∀ r, SignFamily S r → Nonempty (Fin r ↪ (Bool × Fin 4))

lemma CurveTheory.signBound {g : Genus K} (ct : CurveTheory g)
    (hf : CurveFiniteness g) : SignBound K := by
  intro n S h r hs
  have hgen := hf n S h
  rcases Nat.eq_zero_or_pos (g n (equations S)) with hz | hp
  · exact (ct.rational n S h hz r hs).trans (by decide)
  obtain ⟨f⟩ := ct.elliptic n S h (by omega) r hs
  simpa using Fintype.card_le_of_embedding f

lemma LocallySquare.split {S : Set (Vec K d)} {P : Poly K d}
    (h : LocallySquare S P) : SplitOn S P := by
  intro x hx
  obtain ⟨A,B,hB,hAB⟩ := h x hx
  have he := hAB x hx
  rw [map_sub,map_mul,map_pow,map_pow,sub_eq_zero] at he
  refine ⟨eval x A / eval x B,?_⟩
  rw [div_pow, he, mul_div_cancel_right₀ _ (pow_ne_zero _ hB)]

lemma GenericSquare.transport {S T : Set (Vec K d)} {P : Poly K d}
    (h : GenericSquare S P) (he : zar T = zar S) : GenericSquare T P := by
  have tr (p : Poly K d) : Vanishes T p ↔ Vanishes S p := by
    rw [← vanishes_zar, he, vanishes_zar]
  obtain ⟨a,b,hb,heq⟩ := h
  exact ⟨a,b,fun h' => hb ((tr b).mp h'), (tr _).mpr heq⟩

theorem curve_chart {g : Genus K} (ct : CurveTheory g)
    (hf : CurveFiniteness g) {S : Set (Vec K d)} (h : CurveSet S) :
    ∃ C : Chart K d, C.good ∧ C.points ⊆ zar S ∧ (S \ C.points).Finite ∧
      ∀ P, GenericSquare S P → SplitOn C.points P := by
  obtain ⟨C,hg,he,hd,hn⟩ := ct.classify d S h (hf _ _ h)
  exact ⟨C,hg,he ▸ subset_zar C.points,hd,fun P hp =>
    (hn P (hp.transport he)).split⟩

end RDS
