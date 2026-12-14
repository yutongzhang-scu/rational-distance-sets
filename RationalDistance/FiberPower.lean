import RationalDistance.Density

/-! §5. The fibered-power argument. Number-field targets are affine
charts. Non-density is tested by a polynomial outside the defining ideal. -/
noncomputable section
namespace RDS.Ultra
open Filter Set MvPolynomial

structure NumberChart where
  L : Type
  [field : Field L]
  [zero : CharZero L]
  [finite : FiniteDimensional ℚ L]
  n : ℕ
  eqs : Finset (Poly L n)

attribute [instance] NumberChart.field NumberChart.zero NumberChart.finite

def NumberChart.ideal (W : NumberChart) := Ideal.span (W.eqs : Set (Poly W.L W.n))

/-- In applications target marks the affine charts of positive dimensional,
smooth projective geometrically integral varieties of general type. -/
def WeakBL (target : NumberChart → Prop) : Prop :=
  ∀ W, target W → ∃ P : Poly W.L W.n, P ∉ W.ideal ∧
    ∀ x : Vec W.L W.n, (∀ f ∈ W.eqs, eval x f = 0) → eval x P = 0

def Disjoint (L : Type) [Field L] [CharZero L] : Prop :=
  ∀ n (b : Fin n → L), LinearIndependent ℚ b → ∀ c : Fin n → F,
    ∑ i, extend (c i) * diag (b i) = 0 → ∀ i, c i = 0

theorem regular_constants (L : Type) [Field L] [CharZero L] : Disjoint L :=
  fun _ b hb => independent b hb

variable {d r : ℕ} {S : Set (Vec F d)}

/-- A principal open in the base change of a product. An algebraically
closed overfield can be used even when the open has no known rational point. -/
structure BasicOpen (S : Set (Vec F d)) (r : ℕ) where
  Ω : Type
  [fld : Field Ω]
  emb : F →+* Ω
  p : (Fin r → Vec Ω d) → Ω
  poly : Separate p
  witness : Fin r → Vec Ω d
  onVariety : ∀ i, witness i ∈ geometric emb S
  nonzero : p witness ≠ 0

attribute [instance] BasicOpen.fld

def BasicOpen.mem (U : BasicOpen S r) (a : Fin r → S) :=
  U.p (fun i => U.emb ∘ (a i).val) ≠ 0

theorem BasicOpen.hit (U : BasicOpen S r) : ∃ a, U.mem a :=
  hit_open U.emb U.poly U.witness U.onVariety U.nonzero

/-- Restrict a rational map to a chart on the target. Its coordinates
are evaluated in the compositum. The open where they are defined can
be smaller than the domain of the rational map. -/
structure MapChart (S : Set (Vec F d)) (r : ℕ) (W : NumberChart) where
  domain : (Fin r → S) → Prop
  value : (Fin r → S) → Vec (Ext W.L) W.n
  maps : ∀ a, domain a → ∀ f ∈ W.eqs, eval₂ diag (value a) f = 0

def MapChart.meets {W : NumberChart} (ψ : MapChart S r W)
    (P : Poly W.L W.n) : Prop :=
  ∃ U : BasicOpen S r, ∀ a, U.mem a → ψ.domain a ∧ eval₂ diag (ψ.value a) P ≠ 0

theorem impossible_map {target : NumberChart → Prop} (bl : WeakBL target)
    (W : NumberChart) (hw : target W) (ψ : MapChart S r W)
    (hd : ∀ P, P ∉ W.ideal → ψ.meets P) : False := by
  obtain ⟨P,hp,h⟩ := bl W hw
  obtain ⟨U,hu⟩ := hd P hp
  obtain ⟨a,ha⟩ := U.hit
  obtain ⟨ha',hne⟩ := hu a ha
  exact hne (transfer_closed W.eqs P h _ (ψ.maps a ha'))

/-- Generic rank data for a spread-out map and the pluricanonical
system of its target. The parameter filter consists of nonempty opens
of an integral parameter scheme, restricted to its closed points. -/
structure RankLoci where
  Point : Type
  general : Filter Point
  [proper : NeBot general]
  dim : ℕ
  pos : 0 < dim
  mapRank : Point → ℕ
  canRank : Point → ℕ
  smooth : Point → Prop
  good : ∀ᶠ t in general, smooth t
  dominant : ∀ᶠ t in general, mapRank t = dim
  big : ∀ᶠ t in general, canRank t = dim

attribute [instance] RankLoci.proper

theorem RankLoci.specialize (R : RankLoci) :
    ∃ t, R.smooth t ∧ R.mapRank t = R.dim ∧ R.canRank t = R.dim :=
  (R.good.and (R.dominant.and R.big)).exists

/-- Vocabulary for general geometric theorems used in descent.
Family denotes smooth projective families of positive relative dimension
over geometrically integral rational bases. Covers of an arbitrary
positive-dimensional source are not part of this vocabulary. -/
structure SpreadLanguage where
  Family : Type
  TargetC : Type
  familyGT : Family → Prop
  targetGT : TargetC → Prop
  dominantC : Family → ℕ → TargetC → Prop
  dominant : Family → ℕ → NumberChart → Prop
  genericFiber : ∀ n, Ideal (Poly F n) → Family → Prop
  specializes : Family → ℕ → TargetC → RankLoci → Prop

def Abramovich (A : SpreadLanguage) : Prop :=
  ∀ V, A.familyGT V → ∃ r : ℕ, 0 < r ∧
    ∃ W, A.targetGT W ∧ A.dominantC V r W

structure SpreadFacts (A : SpreadLanguage) (gt : BirationalType F)
    (target : NumberChart → Prop) : Prop where
  spread : (∀ W : NumberChart, Disjoint W.L) →
    ∀ n (S : Set (Vec F n)), S.Infinite → PrimeEquations S → gt n (equations S) →
      ∃ V, A.genericFiber n (equations S) V ∧ A.familyGT V
  constructible : ∀ V r W, A.familyGT V → 0 < r → A.targetGT W →
    A.dominantC V r W → ∃ R, A.specializes V r W R
  finiteData : ∀ V r W R, A.specializes V r W R → ∀ t, R.smooth t →
    R.mapRank t = R.dim → R.canRank t = R.dim →
    ∃ Z, target Z ∧ A.dominant V r Z
  pullback : ∀ n (S : Set (Vec F n)) V r W,
    A.genericFiber n (equations S) V → A.dominant V r W → Disjoint W.L →
    ∃ ψ : MapChart S r W, ∀ P, P ∉ W.ideal → ψ.meets P

theorem lemma_5_1 {A : SpreadLanguage} {gt : BirationalType F} {target : NumberChart → Prop}
    (sp : SpreadFacts A gt target) (abr : Abramovich A) (bl : WeakBL target) :
    AffineBL gt := by
  intro n S hi hp hg
  obtain ⟨V,hv,hgt⟩ := sp.spread (fun _ => regular_constants _) n S hi hp hg
  obtain ⟨r,hr,W,hw,hd⟩ := abr V hgt
  obtain ⟨R,hR⟩ := sp.constructible V r W hgt hr hw hd
  obtain ⟨t,ht,hm,hc⟩ := R.specialize
  obtain ⟨Z,hz,hdom⟩ := sp.finiteData V r W R hR t ht hm hc
  obtain ⟨ψ,hψ⟩ := sp.pullback n S V r Z hv hdom (regular_constants Z.L)
  exact impossible_map bl Z hz ψ hψ

end RDS.Ultra

