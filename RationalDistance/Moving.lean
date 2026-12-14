import RationalDistance.SectionGrowth

noncomputable section
namespace RDS.Moving
open Filter
variable {A K : Type} [Field K] {k : ℕ}

/-- Interface for a family of divisors and arbitrary covers of its
base. The partial differentials, section spaces and charts can be
chosen before any cover is specified. -/
structure Family (K A : Type) [Field K] (U : GeneralTuples A) (k : ℕ) where
  Y : Type
  D : Y → A → Prop
  dimA : ℕ
  dim_pos : 0 < dimA
  atlas : Atlas A k
  cover : ∀ m : ℕ, (Fin m → A) → Source k → Prop
  dimension : k + (k+1)*(dimA-1) < (k+1)*dimA →
    ∀ᶠ a in U.generic (k+1), ¬ ∃ x, ∀ i, D x (a i)
  transversality : ∀ r, 0 < r → r ≤ k → ∀ᶠ a in U.generic r, atlas.good r a
  locate : ∀ m a Z, cover m a Z →
    (∀ x, ¬ ∃ j : Fin (k+1) ↪ Fin m, ∀ i, D x (a (j i))) →
    GeneralTuples.Simultaneous k atlas.good a → Located atlas Z
  big : Prop
  twists : big → ∀ M : ℕ, 0 < M → LinearSeries K A U k
  pull : ∀ (hb : big) (M : ℕ) (hm : 0 < M),
    ∀ᶠ m in atTop, ∀ᶠ a in U.generic m,
      ∀ Z, cover m a Z → ∀ v : ((twists hb M hm).sys m a).V,
        v ≠ 0 → ((twists hb M hm).sys m a).vanish v → Nonempty (Forms Z M)

theorem proposition_2_1 {U : GeneralTuples A} (D : Family K A U k)
    (hk : 2 ≤ k) (hb : D.big) :
    ∀ᶠ m in atTop, ∀ᶠ a in U.generic m,
      ∀ Z, D.cover m a Z → Z.ramified → Z.generalType := by
  obtain ⟨q,hq,hpow⟩ := D.atlas.exponent
  let M := multiplicity k q
  have hM : 0 < M := by unfold M multiplicity; positivity
  have hf := D.dimension (GeneralTuples.too_many D.dim_pos)
  filter_upwards [(D.twists hb M hM).estimates.nonzero hk,D.pull hb M hM] with m hn hp
  filter_upwards [hn,hp,U.few D.D hf,
    U.simultaneous k D.atlas.good D.transversality m] with a hs hforms hfew hsim
  intro Z hz hr
  obtain ⟨v,hv,hvan⟩ := hs
  obtain ⟨s⟩ := hforms Z hz v hv hvan
  exact extend_system _ Z hpow (D.locate m a Z hz hfew hsim) hr s

end RDS.Moving



