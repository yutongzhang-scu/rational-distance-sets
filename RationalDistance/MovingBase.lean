import RationalDistance.GeneralPosition
import RationalDistance.Pluriform

/-! §2. Moving divisors. The charts, section spaces, orders, and
pluricanonical linear systems below are parameters. No conclusion about
the Kodaira dimension of a ramified cover is assumed. -/
noncomputable section
namespace RDS.Moving
open Filter Finset
variable {A K : Type} [Field K] {k m : ℕ}

/-- For ideals with nonzero image in the valuation ring, order is
contravariant for inclusion and additive for products. We only require
the order formula on powers of the given product ideal, so that the
order of the zero ideal need not be a natural number. -/
structure Specialization (C : ChartIdeals) (b j : ℕ) where
  ord : Ideal C.R → ℕ
  jac : ord C.J = j
  power : ∀ q : ℕ, ord (C.P^q) = q*b
  mono : ∀ I : Ideal C.R, I ≤ C.J → (∃ q : ℕ, C.P^q ≤ I) → ord C.J ≤ ord I

theorem Specialization.bound {C : ChartIdeals} {b j : ℕ}
    (s : Specialization C b j) {q : ℕ} (h : C.P^q ≤ C.J) : j ≤ q*b := by
  rw [← s.jac, ← s.power]
  exact s.mono _ h ⟨q,le_rfl⟩

/-- The relative products for all lengths 1 through k, on transverse
opens, with a finite affine cover of their disjoint union. -/
structure Atlas (A : Type) (k : ℕ) where
  count : ℕ
  chart : Fin count → ChartIdeals
  good : ∀ r : ℕ, (Fin r → A) → Prop
  smooth : ∀ i (p : Ideal (chart i).R), p.IsPrime →
    ¬(chart i).P ≤ p → ¬(chart i).J ≤ p

theorem Atlas.exponent (B : Atlas A k) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ i, (B.chart i).P^q ≤ (B.chart i).J := by
  apply uniform_power
  intro i p hp hj
  exact of_not_not fun hn => B.smooth i p hp hn hj

/-- A smooth source of a generically finite map. Each prime has
a center on the base. Ratios of sections are taken in the function field. -/
structure Source (k : ℕ) where
  Prime : Type
  loc : Prime → LocalData k
  field : Type
  [coeff : Field field]
  ground : Type
  [baseField : Field ground]
  [alg : Algebra ground field]
  positive : 0 < k
  c : Canonical.Coordinates ground field k

attribute [instance] Source.coeff Source.baseField Source.alg

def Source.forms (Z : Source k) : Set Z.field := {s | Canonical.Regular Z.c 2 s}
def Source.generalType (Z : Source k) := Canonical.FieldGT Z.ground Z.field
def Source.ramified (Z : Source k) := ∀ F,
  (Z.loc F).active.Nonempty → (Z.loc F).divisorial → 2 ≤ (Z.loc F).index

/-- Rational bicanonical forms, expressed relative to one fixed rational
trivialization. The ratios of the very ample system have full rank after
a generically finite pullback. Normality tests regularity in codimension one. -/
structure Forms (Z : Source k) (M : ℕ) where
  I : Type
  base : I
  ample : I → Z.field
  nonzero : ample base ≠ 0
  common : Z.field
  separable : common ≠ 0
  rank : ∃ u : Fin k → I,
    AlgebraicIndependent Z.ground (fun j => ample (u j) / ample base)
  num : I → Z.Prime → ℕ
  thick : ∀ i F j, j ∈ (Z.loc F).active → M*(Z.loc F).bad j ≤ num i F
  normal : ∀ i, (∀ F, (Z.loc F).active.sum (Z.loc F).g ≤ num i F + 2*(Z.loc F).dx) →
    ample i * common ∈ Z.forms

theorem Forms.big {Z : Source k} {M : ℕ} (s : Forms Z M)
    (reg : ∀ i, s.ample i * s.common ∈ Z.forms) : Z.generalType := by
  obtain ⟨u,hu⟩ := s.rank
  refine ⟨k,Z.positive,Z.c,2,by decide,s.ample s.base * s.common,
    mul_ne_zero s.nonzero s.separable,reg s.base,_,hu,?_⟩
  intro j
  rw [← mul_assoc,div_mul_cancel₀ _ s.nonzero]
  exact reg (u j)

def Located (B : Atlas A k) (Z : Source k) : Prop :=
  ∀ F, ∀ t ∈ parts (Z.loc F).active,
    ∃ i, Nonempty (Specialization (B.chart i) (t.sum (Z.loc F).bad) ((Z.loc F).jac t))

theorem extend_system (B : Atlas A k) (Z : Source k)
    {q : ℕ} (hq : ∀ i, (B.chart i).P^q ≤ (B.chart i).J)
    (hl : Located B Z) (hr : Z.ramified)
    (s : Forms Z (multiplicity k q)) : Z.generalType := by
  apply s.big
  intro i
  apply s.normal
  intro F
  apply local_extension (Z.loc F) q _ (hr F) _ (s.thick i F)
  intro t ht
  obtain ⟨j,⟨hj⟩⟩ := hl F t ht
  exact hj.bound (hq j)

/-- The numerical parts of the standard big-divisor and Hilbert
polynomial estimates for a family of systems. The lower bound uses
the twist by a fixed ample correction. The upper bound uses flatness
of the fixed thickening, after shrinking the parameter space. -/
structure Estimates (K A : Type) [Field K] (U : GeneralTuples A) (k : ℕ) where
  sys : ∀ m : ℕ, (Fin m → A) → System K m
  lower : ∃ c : ℕ, ∀ᶠ m in atTop, ∀ᶠ a in U.generic m, Lower (sys m a) k c
  upper : ∃ b : ℕ, ∀ᶠ m in atTop, ∀ᶠ a in U.generic m, Upper (sys m a) k b

theorem Estimates.nonzero {U : GeneralTuples A} (E : Estimates K A U k)
    (hk : 2 ≤ k) : ∀ᶠ m in atTop, ∀ᶠ a in U.generic m,
      ∃ v : (E.sys m a).V, v ≠ 0 ∧ (E.sys m a).vanish v := by
  obtain ⟨c,hc⟩ := E.lower
  obtain ⟨b,hb⟩ := E.upper
  filter_upwards [hc,hb,eventually_gt_atTop (c*b)] with m hl hu hm
  filter_upwards [hl,hu] with a hl' hu'
  exact sections hk _ hm hl' hu'

end RDS.Moving



