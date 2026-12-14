import RationalDistance.CommonDenominator

/-! Constructible rank loci on the base of a spread. Conventions
for an abstract integral base are given by the generic point and a
filter on its closed points. -/
noncomputable section
namespace RDS.Ultra
open Filter Set

structure Base where
  Point : Type
  closed : Type
  inclusion : closed → Point
  η : Point
  general : Filter closed
  [proper : NeBot general]
  constructible : Set Point → Prop
  generic_open : ∀ P, constructible P → η ∈ P →
    ∀ᶠ t in general, inclusion t ∈ P

attribute [instance] Base.proper

structure RankSpread where
  base : Base
  dim : ℕ
  pos : 0 < dim
  mapRank : base.Point → ℕ
  canRank : base.Point → ℕ
  smooth : base.Point → Prop
  smoothGeneric : smooth base.η
  domGeneric : mapRank base.η = dim
  bigGeneric : canRank base.η = dim
  openSmooth : base.constructible {t | smooth t}
  imageMap : base.constructible {t | mapRank t = dim}
  imageCan : base.constructible {t | canRank t = dim}

def RankSpread.loci (T : RankSpread) : RankLoci where
  Point := T.base.closed
  general := T.base.general
  dim := T.dim
  pos := T.pos
  mapRank t := T.mapRank (T.base.inclusion t)
  canRank t := T.canRank (T.base.inclusion t)
  smooth t := T.smooth (T.base.inclusion t)
  good := T.base.generic_open _ T.openSmooth T.smoothGeneric
  dominant := T.base.generic_open _ T.imageMap T.domGeneric
  big := T.base.generic_open _ T.imageCan T.bigGeneric

/-- Spreading out a source and a generically finite pluricanonical
system. A family can be shrunk to a dense open on the base. -/
structure SourceSpread (A : SpreadLanguage) (d : ℕ) (I : Ideal (Poly F d)) where
  base : Base
  dim : ℕ
  positive : 0 < dim
  smooth : base.Point → Prop
  rank : base.Point → ℕ
  openSmooth : base.constructible {t | smooth t}
  imageRank : base.constructible {t | rank t = dim}
  genericSmooth : smooth base.η
  genericRank : rank base.η = dim
  shrink : ∀ U ∈ base.general,
    (∀ t ∈ U, smooth (base.inclusion t)) →
    (∀ t ∈ U, rank (base.inclusion t) = dim) →
    ∃ V, A.genericFiber d I V ∧ A.familyGT V

theorem SourceSpread.family {A : SpreadLanguage} {d : ℕ} {I : Ideal (Poly F d)}
    (T : SourceSpread A d I) : ∃ V, A.genericFiber d I V ∧ A.familyGT V := by
  have h := (T.base.generic_open _ T.openSmooth T.genericSmooth).and
    (T.base.generic_open _ T.imageRank T.genericRank)
  exact T.shrink _ h (fun _ ht => ht.1) (fun _ ht => ht.2)

structure DescentFacts (A : SpreadLanguage) (gt : BirationalType F)
    (target : NumberChart → Prop) : Prop where
  source : (∀ W : NumberChart, Disjoint W.L) →
    ∀ n (S : Set (Vec F n)), S.Infinite → PrimeEquations S → gt n (equations S) →
      Nonempty (SourceSpread A n (equations S))
  chevalley : ∀ V r W, A.familyGT V → 0 < r → A.targetGT W →
    A.dominantC V r W → ∃ R : RankSpread, A.specializes V r W R.loci
  finiteData : ∀ V r W R, A.specializes V r W R → ∀ t, R.smooth t →
    R.mapRank t = R.dim → R.canRank t = R.dim →
    ∃ Z, target Z ∧ A.dominant V r Z
  localization : ∀ n (S : Set (Vec F n)) V r W,
    A.genericFiber n (equations S) V → A.dominant V r W → Disjoint W.L →
    ∃ B : FiberRing S r W, Nonempty (FractionEmbedding B)

theorem DescentFacts.spreadFacts {A : SpreadLanguage} {gt : BirationalType F}
    {target : NumberChart → Prop} (D : DescentFacts A gt target) : SpreadFacts A gt target where
  spread := by
    intro h n S hi hp hg
    obtain ⟨T⟩ := D.source h n S hi hp hg
    exact T.family
  constructible := by
    intro V r W hv hr hw h
    obtain ⟨T,ht⟩ := D.chevalley V r W hv hr hw h
    exact ⟨T.loci,ht⟩
  finiteData := D.finiteData
  pullback := by
    intro n S V r W hV hd hL
    obtain ⟨B,⟨e⟩⟩ := D.localization n S V r W hV hd hL
    obtain ⟨ψ⟩ := e.chart.coords.common
    exact ⟨ψ.chart,ψ.dominant⟩

end RDS.Ultra

