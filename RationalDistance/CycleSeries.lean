import RationalDistance.FiberCycles

/-! Use arbitrary subcycles of a divisor, then take the reduced odd subcycle.
The boundary of the affine trivialization is fixed and has finitely many
divisorial components. -/
noncomputable section
namespace RDS.Birational
open Filter Finset
variable {L R A : Type} [Field L] [Field R] [Algebra L R] {k n : ℕ}
    {Y : Model L R k} {U : GeneralTuples A}

def Avoid (U : GeneralTuples A) (H : Y.Point → A → L) :=
  ∀ y, ∀ᶠ a in U.generic 1, H y (a 0) ≠ 0

/-- Restriction to a general fiber commutes with taking an arbitrary
effective combination of the components. 'reference' denotes one
effective representative of the numerical class of this combination. -/
structure Restrictions (C : Cycles Y U n) (H : Y.Point → A → L) where
  reference : (Fin n → ℕ) → Y.V → ℤ
  effective : ∀ w, Y.Effective (reference w)
  equivalent : ∀ w, ∀ᶠ a in U.generic 1, Y.Effective (C.cycle w (a 0)) ∧
    Y.Equivalent (C.cycle w (a 0)) (reference w)
  supported : ∀ w x, ∀ᶠ a in U.generic 1,
    H x (a 0) ≠ 0 → Y.mult x (C.cycle w (a 0)) = 0

/-- Restriction of the divisor of a section in a rational trivialization.
On the affine open its order is the order of the representing function.
The bad divisorial valuations on the model form a finite set. -/
structure Trivialization (C : Cycles Y U n) (H : Y.Point → A → L)
    (m : Fin n → ℕ) (f : A → R) where
  boundary : Finset Y.V
  equation : ∀ᶠ a in U.generic 1, ∀ v, Y.log v = 1 → v ∉ boundary →
    Y.ord v (f (a 0)) = C.cycle m (a 0) v

variable {C : Cycles Y U n} {H : Y.Point → A → L} {m : Fin n → ℕ} {f : A → R}
    (D : Restrictions C H) (h : Avoid (Y := Y) U H)

def Restrictions.member (D : Restrictions C H) (h : Avoid (Y := Y) U H)
    (w : Fin n → ℕ) : Model.Series Y U where
  D := C.cycle w
  ref := D.reference w
  effective := D.effective w
  members := D.equivalent w
  proper := by
    intro x
    filter_upwards [h x,D.supported w x] with a ha he
    exact he ha

/-- A general member has zero order along every fixed boundary prime.
The multiplicity estimate also controls centers in higher codimension. -/
theorem disjoint_boundary (S : Model.Series Y U) (p : Y.Positivity)
    (b : Finset Y.V) :
    ∀ᶠ a in U.generic 1, ∀ v ∈ b, S.D (a 0) v ≤ 0 := by
  have hs : ∀ᶠ a in U.generic 1, ∀ v : b, Y.mult (Y.center v) (S.D (a 0)) = 0 :=
    eventually_all.mpr fun v => S.proper _
  filter_upwards [hs,S.members] with a ha he v hv
  have hh := p.threshold _ he.1 v
  rw [show Y.mult (Y.center v) (S.D (a 0)) = 0 from ha ⟨v,hv⟩] at hh
  simpa using hh

theorem Restrictions.odd (tr : Trivialization C H m f) (p : Y.Positivity)
    (hk : 2 ≤ k) :
    ∀ᶠ a in U.generic 1, ∀ v, Y.log v = 1 →
      0 < (D.member h (oddWeights m)).D (a 0) v → Odd (Y.ord v (f (a 0))) := by
  filter_upwards [C.general_simple hk, tr.equation,
    disjoint_boundary (D.member h (oddWeights m)) p tr.boundary] with a hs he hd v hv hp
  have hout : v ∉ tr.boundary := fun hm => (hd v hm).not_gt hp
  rw [he _ hv hout]
  exact C.odd_order m (hs v hv) hp

/-- The incidence dimension estimates are required for ordinary incidence
schemes, independently of a cover of the ground variety. -/
structure Incidences (C : Cycles Y U n) where
  fiber : (Fin n → ℕ) → Y.Point → ℕ
  dim : (Fin n → ℕ) → ℕ → ℕ
  proper : ∀ w x, (∀ᶠ a in U.generic 1, Y.mult x (C.cycle w (a 0)) = 0) →
    fiber w x ≤ k - 1
  dimension : ∀ w r b, (∀ x, fiber w x ≤ b) → dim w r ≤ k + r*b
  missing : ∀ w r, dim w r < r*k → ∀ᶠ a in U.generic r,
    ¬ ∃ x, ∀ i, 0 < Y.mult x (C.cycle w (a i))

def Restrictions.incidence (w : Fin n → ℕ) (I : Incidences C) (hk : 0 < k) :
    Model.IncidenceBound (D.member h w) where
  dimA := k
  pos := hk
  fiberDim := I.fiber w
  proper_fiber := I.proper w
  dim := I.dim w
  product := I.dimension w
  image := I.missing w

end RDS.Birational
