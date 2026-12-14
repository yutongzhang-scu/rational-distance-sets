import RationalDistance.MovingBase

/-! §2. Uniform twists and Hilbert growth. The lower bound on mD₀
is taken along residue classes of the very ample multiple. The upper
bound uses the common Hilbert polynomial of the flat thickening. -/
noncomputable section
namespace RDS.Moving
open Filter Module Finset
variable {K A : Type} [Field K] {U : GeneralTuples A} {k : ℕ}

lemma shifted_power {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (m+1)^k ≤ 2^k*m^k := by
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

/-- Residue classes of a Kodaira decomposition. Multiplication by
the effective part maps this space into H⁰(2K + mD₀ - L - P). -/
structure Residues (k : ℕ) where
  l : ℕ
  pos : 0 < l
  h : Fin l → ℕ → ℕ
  hilbert : ∀ r, ∃ c : ℕ, ∀ᶠ n in atTop, n^k ≤ c*h r n

def Residues.index (P : Residues k) (m : ℕ) : Fin P.l :=
  ⟨m % P.l, Nat.mod_lt m P.pos⟩

def Residues.size (P : Residues k) (m : ℕ) := P.h (P.index m) (m / P.l)

theorem Residues.growth (P : Residues k) :
    ∃ C : ℕ, ∀ᶠ m in atTop, m^k ≤ C * P.size m := by
  choose c hc using P.hilbert
  have hall : ∀ᶠ n in atTop, ∀ i, n^k ≤ c i * P.h i n :=
    eventually_all.mpr hc
  obtain ⟨N,hN⟩ := eventually_atTop.1 hall
  refine ⟨(P.l*2)^k * univ.sup c,?_⟩
  filter_upwards [eventually_ge_atTop ((N+1)*P.l)] with m hm
  have hn := (Nat.le_div_iff_mul_le P.pos).mpr hm
  have hdiv := Nat.mod_add_div m P.l
  have hmod := Nat.mod_lt m P.pos
  have hscale : m ≤ P.l * 2 * (m / P.l) := by
    have hx := Nat.mul_le_mul_left P.l (show 1 ≤ m / P.l by omega)
    rw [mul_assoc,two_mul,mul_add]
    omega
  calc
    m^k ≤ (P.l*2*(m/P.l))^k := Nat.pow_le_pow_left hscale _
    _ = (P.l*2)^k * (m/P.l)^k := mul_pow _ _ _
    _ ≤ (P.l*2)^k * (c (P.index m)*P.size m) :=
      Nat.mul_le_mul_left _ (hN _ (by omega) _)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_sup (mem_univ _)))

/-- A line bundle group written additively. The two sheaves used
to multiply sections are expressed by their divisor classes. -/
structure TwistGroup (A : Type) where
  Pic : Type
  [group : AddCommGroup Pic]
  D : A → Pic
  D₀ : Pic
  K₂ : Pic
  L : Pic
  P : Pic
  H : Pic
  neutral : AddSubgroup Pic
  equivalent : ∀ a, D a - D₀ ∈ neutral
  gg : Pic → Prop
  zero : gg 0
  tensor : ∀ x y, gg x → gg y → gg (x+y)
  poincare : ∀ t ∈ neutral, gg (P+t)
  ample : gg (H-K₂+L)
  complement : ∀ a, gg (H-D a)

attribute [instance] TwistGroup.group

namespace TwistGroup
variable (T : TwistGroup A) {m : ℕ}

def total (a : Fin m → A) := T.K₂ + ∑ i, T.D (a i) - T.L
def fixed (m : ℕ) := T.K₂ + m • T.D₀ - T.L - T.P

theorem correct (a : Fin m → A) : T.gg (T.total a - T.fixed m) := by
  have hc : ∑ i, (T.D (a i) - T.D₀) ∈ T.neutral :=
    T.neutral.sum_mem fun _ _ => T.equivalent _
  have he : T.total a - T.fixed m = T.P + ∑ i, (T.D (a i) - T.D₀) := by
    simp only [total,fixed,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin]
    abel
  rw [he]
  exact T.poincare _ hc

theorem sum_gg {ι : Type} (s : Finset ι) (f : ι → T.Pic) (h : ∀ i, T.gg (f i)) :
    T.gg (s.sum f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using T.zero
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact T.tensor _ _ (h i) ih

theorem dominate (a : Fin m → A) : T.gg ((m+1) • T.H - T.total a) := by
  have he : (m+1) • T.H - T.total a =
      T.H - T.K₂ + T.L + ∑ i, (T.H - T.D (a i)) := by
    simp only [total,add_smul,one_smul,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin]
    abel
  rw [he]
  exact T.tensor _ _ T.ample (T.sum_gg _ _ fun _ => T.complement _)

end TwistGroup

/-- External input from the Hilbert polynomial, the Poincaré bundle
and multiplication by a section avoiding the associated points.
Only fixed twists are used in the growth assumptions. -/
structure LinearSeries (K A : Type) [Field K] (U : GeneralTuples A) (k : ℕ) where
  sys : ∀ m, (Fin m → A) → System K m
  T : TwistGroup A
  residues : Residues k
  thick : ℕ → ℕ
  hilbert : ∃ b : ℕ, ∀ᶠ n in atTop, thick n ≤ b*n^(k-2)
  multiply : ∀ᶠ m in atTop, ∀ᶠ a in U.generic m,
    T.gg (T.total a - T.fixed m) →
    ∃ f : (Fin (residues.size m) → K) →ₗ[K] (sys m a).V, Function.Injective f
  avoid : ∀ᶠ m in atTop, ∀ᶠ a in U.generic m,
    T.gg ((m+1) • T.H - T.total a) → ∀ i,
    ∃ f : (sys m a).W i →ₗ[K] (Fin (thick (m+1)) → K), Function.Injective f

def LinearSeries.estimates (E : LinearSeries K A U k) : Estimates K A U k where
  sys := E.sys
  lower := by
    obtain ⟨c,hc⟩ := E.residues.growth
    refine ⟨c,?_⟩
    filter_upwards [hc,E.multiply] with m hm h
    filter_upwards [h] with a ha
    obtain ⟨f,hf⟩ := ha (E.T.correct a)
    exact ⟨_,f,hf,hm⟩
  upper := by
    obtain ⟨b,hb⟩ := E.hilbert
    obtain ⟨N,hN⟩ := eventually_atTop.1 hb
    refine ⟨b*2^(k-2),?_⟩
    filter_upwards [eventually_gt_atTop N,E.avoid] with m hm h
    filter_upwards [h] with a ha i
    obtain ⟨f,hf⟩ := ha (E.T.dominate a) i
    refine ⟨_,f,hf,(hN _ (by omega)).trans ?_⟩
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (shifted_power (by omega) _)

end RDS.Moving



