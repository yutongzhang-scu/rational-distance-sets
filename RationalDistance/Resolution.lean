import RationalDistance.Incidence

/-! Change of ground field and resolution for the geometric argument.
This file states the comparison obligations explicitly. -/
noncomputable section
namespace RDS.Chord
open Filter Set MvPolynomial Matrix
variable {K : Type} [Field K] {d : ℕ}

/-- Square-root relations in the coordinate ring, obtained without
extracting square roots in the ground field. -/
theorem square_equations {m : ℕ} {S : Set (Vec K d)} (p : Fin m → Poly K d)
    {T : Set (Vec K (d+m))} (ht : T ⊆ locus S p) (i : Fin m) :
    res T (rename (Fin.castAdd m) (p i)) = res T (X (Fin.natAdd d i)) ^ 2 := by
  rw [← map_pow]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply res_zero.mpr
  intro x hx
  rw [map_sub,eval_rename,map_pow,eval_X,sub_eq_zero]
  exact (ht hx).2 i

/-- Objects used to compare the projective resolution to the affine
model. The cover relation is independent of the base being of general type. -/
structure Model (S : Set (Vec K d)) where
  L : Type
  [field : Field L]
  [char : CharZero L]
  emb : K →+* L
  root : L
  sqrt : root^2 = -1
  k : ℕ
  dim : Algebra.trdeg K (CoordRing S) = (k : Cardinal)
  U : GeneralTuples (Vec L d)
  opens : RealizesOpens emb S U
  D : Moving.Family L (Vec L d) U k
  N : Numerical D
  J : JetChart L k
  [extChar : CharZero J.E]
  I : Intersection N J
  B : Branch D

attribute [instance] Model.field Model.char Model.extChar

def Model.matches {S : Set (Vec K d)} (M : Model S) (m : ℕ)
    (a : Fin m → S) (Z : Moving.Source M.k) :=
  M.D.cover m (fun i => M.emb ∘ (a i).val) Z ∧
    SquarePullback M.B (fun i => M.emb ∘ (a i).val) Z

/-- Interface to resolution, normalization, and pullback of divisorial
orders. This comparison does not assert a Kodaira-dimension bound. -/
def Comparison (gt : BirationalType K) (G : Gram K d)
    {S : Set (Vec K d)} (M : Model S) :=
  ∀ᶠ m in (atTop : Filter ℕ), ∀ᶠ b in M.U.generic m,
    ∀ a : Fin m → S, (fun i => M.emb ∘ (a i).val) = b →
    ∀ T : Set (Vec K (d+m)), T.Infinite → PrimeEquations T → Dominates S T →
    base '' T ⊆ zar S →
    (∀ i : Fin m, res T (rename (Fin.castAdd m) (distPoly G (a i).val)) =
      res T (X (Fin.natAdd d i)) ^ 2) →
    ∃ Z, M.matches m a Z ∧ (Z.generalType ↔ gt (d+m) (equations T))

def Nondegenerate (G : Gram K d) (W : Submodule K (Ambient K d)) :=
  ∀ v ∈ W, (∀ u ∈ W, pair G v u = 0) → v = 0

/-- Point-set interface to the geometric constructions on a resolved
quadric section. No compatibility or rational-square hypothesis on S. -/
def Resolution [LinearOrder K] (gt : BirationalType K) :=
  ∀ d (G : Gram K d) (S : Set (Vec K d)), Positive G →
    S.Infinite → PrimeEquations S → 1 < Algebra.trdeg K (CoordRing S) →
    (∀ x y : Vec K d, pair G (w G x) (w G y) = quad G (x-y)) →
    Nondegenerate G (Submodule.span K (w G '' S)) →
    ∃ M : Model S, Comparison gt G M

theorem model_anchors {gt : BirationalType K} {G : Gram K d}
    {S : Set (Vec K d)} (hd : 1 < Algebra.trdeg K (CoordRing S))
    (M : Model S) (cmp : Comparison gt G M) :
    ∃ (m : ℕ) (a : Fin m → S), AllLifts gt S (fun i => distPoly G (a i).val) := by
  rw [M.dim] at hd
  have hk : 2 ≤ M.k := by exact_mod_cast hd
  obtain ⟨m,hm,hc⟩ := ((theorem_3_1 M.N M.J M.I M.B hk M.root M.sqrt).and cmp).exists
  obtain ⟨a,ha,hcmp⟩ := choose_anchors M.opens (hm.and hc)
  refine ⟨m,a,?_⟩
  intro T ht hi hp hdom
  have hb : base '' T ⊆ zar S := by
    rintro _ ⟨x,hx,rfl⟩
    exact (ht hx).1
  obtain ⟨Z,⟨hz,hs⟩,he⟩ := hcmp a rfl T hi hp hdom hb (square_equations _ ht)
  exact he.mp (ha Z hz hs)

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem anchors {gt : BirationalType K} (R : Resolution gt)
    {G : Gram K d} (hg : Positive G) (S : Set (Vec K d))
    (hi : S.Infinite) (hp : PrimeEquations S) (hd : ¬AlgebraicDimensionLEOne S) :
    ∃ (m : ℕ) (a : Fin m → S), AllLifts gt S (fun i => distPoly G (a i).val) := by
  have ht := lt_of_not_ge (mt (dimension_iff_trdeg S).mpr hd)
  obtain ⟨M,cmp⟩ := R d G S hg hi hp ht (distance _ hg.1)
    (span_of_dense hg hi _ fun x hx => Submodule.subset_span (mem_image_of_mem _ hx))
  exact model_anchors ht M cmp

theorem dimension_bound {gt : BirationalType K} (R : Resolution gt) (bl : AffineBL gt)
    {G : Gram K d} (hg : Positive G) {S : Set (Vec K d)} (hc : Compatible G S) :
    AlgebraicDimensionLEOne S :=
  corollary_3_2 bl (anchors R hg) hc

end RDS.Chord

