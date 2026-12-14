import RationalDistance.GeneralPosition
import RationalDistance.Pluriform

/-! A second proof of the moving divisor criterion using discrepancies.
All valuations in this file are normalized. On a smooth model the
log discrepancy of a prime on the model is one. We test pluriforms
on *all* divisorial valuations, including exceptional ones. -/

noncomputable section
namespace RDS.Birational
open Filter Finset
variable {L R E A : Type} [Field L] [Field R] [Field E]
    [Algebra L R] [Algebra L E] {k m : ℕ}

/-- A smooth model represented by pullbacks of its Cartier divisors to
divisorial valuations. The canonical divisor uses a fixed rational volume
form. The map 'center' chooses a closed point in the center. -/
structure Model (L R : Type) [Field L] [Field R] [Algebra L R] (k : ℕ) where
  Point : Type
  V : Type
  center : V → Point
  ord : V → R → ℤ
  log : V → ℕ
  positive : ∀ v, 0 < log v
  K : V → ℤ
  Cartier : AddSubgroup (V → ℤ)
  canonical : K ∈ Cartier
  trivial : AddSubgroup (V → ℤ)
  degree : (V → ℤ) → ℕ
  mult : Point → (V → ℤ) → ℕ
  Curve : Type
  onCurve : Curve → Point
  dot : (V → ℤ) → Curve → ℤ
  top : (V → ℤ) → ℤ

namespace Model
variable (Y : Model L R k)

def Effective (D : Y.V → ℤ) := D ∈ Y.Cartier ∧ ∀ v, 0 ≤ D v
def Equivalent (D D' : Y.V → ℤ) := D - D' ∈ Y.trivial
def Nef (D : Y.V → ℤ) := ∀ C, 0 ≤ Y.dot D C
def Section (D : Y.V → ℤ) (s : R) := s ≠ 0 ∧ ∀ v, 0 ≤ Y.ord v s + D v

/-- The field criterion for bigness, using a linear system with
algebraically independent ratios. -/
def Big (D : Y.V → ℤ) :=
  ∃ n : ℕ, 0 < n ∧ ∃ s : R, Y.Section (n • D) s ∧ ∃ f : Fin k → R,
    AlgebraicIndependent L f ∧ ∀ i, Y.Section (n • D) (f i * s)

/-- Geometry used for arbitrary Cartier divisors on a smooth projective model.
The order estimate is the local inequality lct ≥ 1/multiplicity. -/
structure Positivity : Prop where
  mult_degree : ∀ D, Y.Effective D → ∀ x, Y.mult x D ≤ Y.degree D
  threshold : ∀ D, Y.Effective D → ∀ v, D v ≤ (Y.mult (Y.center v) D : ℤ) * Y.log v
  sameDegree : ∀ D D', Y.Effective D → Y.Effective D' → Y.Equivalent D D' →
    Y.degree D = Y.degree D'
  sameCurve : ∀ D D', Y.Effective D → Y.Effective D' → Y.Equivalent D D' →
    ∀ C, Y.dot D C = Y.dot D' C
  effective_intersection : ∀ D, Y.Effective D → ∀ C, Y.mult (Y.onCurve C) D = 0 →
    0 ≤ Y.dot D C
  nef_big : ∀ D, Y.Effective D → Y.Nef D → 0 < Y.top D → Y.Big D
  big_open : ∀ D, D ∈ Y.Cartier → Y.Big D → ∀ H ∈ Y.Cartier,
    ∀ᶠ n : ℕ in atTop, Y.Big (H + n • D)
  big_numerical : ∀ D D', D ∈ Y.Cartier → D' ∈ Y.Cartier →
    Y.Equivalent D D' → Y.Big D' → Y.Big D

/-- Divisorial data for a finite separable extension. 'form' is the coefficient
of the pulled back rational volume form in the chosen frame. The two order
identities are the ordinary extension law and the tame different formula.
The regularity test is the codimension-one criterion on a smooth proper model. -/
structure Extension (φ : R →ₐ[L] E) where
  W : Type
  below : W → Y.V
  e : W → ℕ
  pos : ∀ w, 0 < e w
  ord : W → E → ℤ
  pull : ∀ w r, ord w (φ r) = (e w : ℤ) * Y.ord (below w) r
  power : ∀ w r (n : ℕ), ord w (r ^ n) = (n : ℤ) * ord w r
  product : ∀ w a b, a ≠ 0 → b ≠ 0 → ord w (a*b) = ord w a + ord w b
  c : Canonical.Coordinates L E k
  form : E
  nonzero : form ≠ 0
  canonicalOrder : W → ℤ
  different : ∀ w, canonicalOrder w = (e w : ℤ) *
    (Y.K (below w) + Y.log (below w)) - 1
  regular : ∀ n : ℕ, 0 < n → ∀ b : E, b ≠ 0 →
    (∀ w, 0 ≤ ord w b + n * canonicalOrder w) →
    Canonical.Regular c n (b * form ^ n)

variable {Y} {φ : R →ₐ[L] E} (Z : Y.Extension φ)

/-- Pull back a big divisor bounded by a positive multiple of the canonical divisor. -/
theorem Extension.of_big {D : Y.V → ℤ} (hk : 0 < k)
    (hb : Y.Big D) {N : ℕ} (hN : 0 < N)
    (h : ∀ w, (Z.e w : ℤ) * D (Z.below w) ≤ N * Z.canonicalOrder w) :
    Canonical.FieldGT L E := by
  obtain ⟨n,hn,s,hs,f,hf,hsec⟩ := hb
  have hreg (a : R) (ha : Y.Section (n • D) a) :
      Canonical.Regular Z.c (n*N) (φ a * Z.form^(n*N)) := by
    apply Z.regular _ (Nat.mul_pos hn hN) (φ a) ((map_ne_zero_iff _ φ.injective).mpr ha.1)
    intro w
    rw [Z.pull,Nat.cast_mul]
    have ha' := ha.2 (Z.below w)
    simp only [Pi.smul_apply,nsmul_eq_mul] at ha'
    have hl := mul_nonneg (show (0:ℤ) ≤ Z.e w by simp) ha'
    have hh := mul_le_mul_of_nonneg_left (h w) (Int.natCast_nonneg n)
    linarith only [hl,hh]
  refine ⟨k,hk,Z.c,n*N,Nat.mul_pos hn hN,_,mul_ne_zero
    ((map_ne_zero_iff _ φ.injective).mpr hs.1) (pow_ne_zero _ Z.nonzero),hreg _ hs,
    φ ∘ f,?_,?_⟩
  · exact hf.map' (f := φ) φ.injective
  intro i
  simpa only [Function.comp_apply,map_mul,mul_assoc] using hreg _ (hsec i)

variable {U : GeneralTuples A}

/-- The moving members are supplied by their total transforms. Generality
is the filter of nonempty opens on each finite parameter power. -/
structure Series (Y : Model L R k) (U : GeneralTuples A) where
  D : A → Y.V → ℤ
  ref : Y.V → ℤ
  effective : Y.Effective ref
  members : ∀ᶠ a in U.generic 1, Y.Effective (D (a 0)) ∧ Y.Equivalent (D (a 0)) ref
  proper : ∀ x, ∀ᶠ a in U.generic 1, Y.mult x (D (a 0)) = 0

def Series.ramified (S : Series Y U) (a : Fin m → A) (Z : Y.Extension φ) :=
  ∀ w, Y.log (Z.below w) = 1 → ∀ i, 0 < S.D (a i) (Z.below w) → 2 ≤ Z.e w

/-- Standard incidence dimension estimates, before using any degree or
ramification information. -/
structure IncidenceBound (S : Series Y U) where
  dimA : ℕ
  pos : 0 < dimA
  fiberDim : Y.Point → ℕ
  proper_fiber : ∀ x, (∀ᶠ a in U.generic 1, Y.mult x (S.D (a 0)) = 0) →
    fiberDim x ≤ dimA - 1
  dim : ℕ → ℕ
  product : ∀ r b, (∀ x, fiberDim x ≤ b) → dim r ≤ k + r*b
  image : ∀ r, dim r < r*dimA → ∀ᶠ a in U.generic r,
    ¬ ∃ x, ∀ i, 0 < Y.mult x (S.D (a i))

variable (S : Series Y U)

theorem Series.few (I : IncidenceBound S) (m : ℕ) :
    ∀ᶠ a in U.generic m, ∀ x, ¬ ∃ j : Fin (k+1) ↪ Fin m,
      ∀ i, 0 < Y.mult x (S.D (a (j i))) := by
  have hd := I.product (k+1) (I.dimA-1) (fun x => I.proper_fiber x (S.proper x))
  exact U.few (fun x a => 0 < Y.mult x (S.D a))
    (I.image _ (lt_of_le_of_lt hd (GeneralTuples.too_many I.pos)))

theorem Series.nef (p : Y.Positivity) : Y.Nef S.ref := by
  intro C
  letI := U.proper 1
  obtain ⟨a,⟨he,hn⟩,h⟩ := (S.members.and (S.proper (Y.onCurve C))).exists
  rw [← p.sameCurve _ _ he S.effective hn]
  exact p.effective_intersection _ he C h

def Series.den (S : Series Y U) := 2 * k * (Y.degree S.ref + 1)
def Series.sum (S : Series Y U) (a : Fin m → A) := ∑ i, S.D (a i)

theorem Series.bound (p : Y.Positivity) {a : Fin m → A}
    (hm : ∀ i, Y.Effective (S.D (a i)) ∧ Y.Equivalent (S.D (a i)) S.ref)
    (ht : ∀ x, ¬ ∃ j : Fin (k+1) ↪ Fin m, ∀ i, 0 < Y.mult x (S.D (a (j i))))
    (v : Y.V) : S.sum a v ≤ (k * (Y.degree S.ref + 1) * (Y.log v) : ℕ) := by
  classical
  let x := Y.center v
  let t := univ.filter (fun i => 0 < Y.mult x (S.D (a i)))
  have hcard : t.card ≤ k := by
    by_contra! h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin (k+1)) (β := ↥t) (by simpa using h)
    exact ht x ⟨e.trans (Function.Embedding.subtype _),fun i => (mem_filter.mp (e i).property).2⟩
  have hu (i) : S.D (a i) v ≤ ((Y.degree S.ref + 1) * Y.log v : ℕ) := by
    apply (p.threshold _ (hm i).1 v).trans
    push_cast
    gcongr
    have h := p.mult_degree _ (hm i).1 x
    rw [p.sameDegree _ _ (hm i).1 S.effective (hm i).2] at h
    exact_mod_cast h.trans (Nat.le_succ _)
  have he : S.sum a v = ∑ i ∈ t, S.D (a i) v := by
    rw [Series.sum,sum_apply]
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have hz : Y.mult x (S.D (a i)) = 0 := by
      simpa [t,hi] using hn
    have h := p.threshold _ (hm i).1 v
    rw [show Y.mult (Y.center v) (S.D (a i)) = 0 from hz] at h
    exact le_antisymm (by simpa using h) ((hm i).1.2 _)
  rw [he]
  apply (t.sum_le_card_nsmul _ _ fun i _ => hu i).trans
  rw [nsmul_eq_mul, mul_assoc k]
  exact_mod_cast Nat.mul_le_mul_right _ hcard

/-- In both cases the product of index and log discrepancy is at least two
when there is any boundary contribution. -/
theorem discrepancy_estimate {e a c : ℕ} (he : 0 < e) (ha : 0 < a) {b : ℤ}
    (h : b ≤ (c*a : ℕ)) (hr : a = 1 → 0 < b → 2 ≤ e) :
    (e : ℤ) * b ≤ ((2*c : ℕ) : ℤ) * (e * (a : ℤ) - 1) := by
  have hp : 1 ≤ (e : ℤ) * a := by exact_mod_cast Nat.mul_pos he ha
  by_cases hb : 0 < b
  · have h2 : 2 ≤ (e : ℤ) * a := by
      exact_mod_cast (show 2 ≤ e*a by
        by_cases h1 : a = 1
        · rw [h1,mul_one]; exact hr h1 hb
        exact le_trans (by omega : 2 ≤ a) (Nat.le_mul_of_pos_left _ he))
    push_cast at h ⊢
    have H := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg e)
    have hh := mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg c)
    linarith only [H,hh]
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hb)).trans
    (mul_nonneg (by positivity) (by linarith))

theorem Series.ramification_inequality (p : Y.Positivity) {a : Fin m → A}
    (hm : ∀ i, Y.Effective (S.D (a i)) ∧ Y.Equivalent (S.D (a i)) S.ref)
    (ht : ∀ x, ¬ ∃ j : Fin (k+1) ↪ Fin m, ∀ i, 0 < Y.mult x (S.D (a (j i))))
    (hr : S.ramified a Z) (w : Z.W) :
    (Z.e w : ℤ) * (S.den • Y.K + S.sum a) (Z.below w) ≤
      S.den * Z.canonicalOrder w := by
  have hv := S.bound p hm ht (Z.below w)
  have he : Y.log (Z.below w) = 1 → 0 < S.sum a (Z.below w) → 2 ≤ Z.e w := by
    intro h1 h
    by_contra hn
    apply (not_lt.mpr _ : ¬0 < S.sum a (Z.below w)) h
    rw [Series.sum,sum_apply]
    exact sum_nonpos fun i _ => le_of_not_gt (fun hp => hn (hr w h1 i hp))
  have hh := discrepancy_estimate (Z.pos w) (Y.positive _) hv he
  rw [Z.different,Pi.add_apply,Pi.smul_apply,nsmul_eq_mul]
  unfold Series.den
  push_cast at hh ⊢
  linarith only [hh]

/-- Proposition 2.1. The threshold depends on the family, and the selected
open works simultaneously for every finite extension with the indicated
ramification. -/
theorem proposition_2_1 (p : Y.Positivity) (I : IncidenceBound S) (hk : 0 < k)
    (hb : Y.Big S.ref) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ a in U.generic m, ∀ (E : Type) [Field E] [Algebra L E]
      (φ : R →ₐ[L] E) (Z : Y.Extension φ), S.ramified a Z → Canonical.FieldGT L E := by
  have hn : 0 < S.den := by unfold Series.den; positivity
  have hc := Y.Cartier.nsmul_mem Y.canonical S.den
  filter_upwards [p.big_open _ S.effective.1 hb _ hc] with m hm
  filter_upwards [U.each (fun x => Y.Effective (S.D x) ∧ Y.Equivalent (S.D x) S.ref) S.members m,S.few I m] with a ha ht
  intro E _ _ φ Z hr
  have hmem : S.sum a ∈ Y.Cartier := Y.Cartier.sum_mem fun i _ => (ha i).1.1
  have he : Y.Equivalent (S.den • Y.K + S.sum a) (S.den • Y.K + m • S.ref) := by
    unfold Equivalent
    rw [add_sub_add_left_eq_sub]
    have h : ∑ i, (S.D (a i) - S.ref) ∈ Y.trivial :=
      Y.trivial.sum_mem fun i _ => (ha i).2
    simpa only [sum_sub_distrib, sum_const,card_univ,Fintype.card_fin,Series.sum] using h
  have hbig := p.big_numerical _ _ (Y.Cartier.add_mem hc hmem)
    (Y.Cartier.add_mem hc (Y.Cartier.nsmul_mem S.effective.1 m)) he hm
  exact Z.of_big hk hbig hn (S.ramification_inequality Z p ha ht hr)

end Model
end RDS.Birational
