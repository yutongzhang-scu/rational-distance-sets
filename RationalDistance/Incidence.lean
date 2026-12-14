import RationalDistance.Moving
import RationalDistance.LocalOdd

/-! §3. Intersection argument for the reduced odd part of the
incidence divisor. -/
noncomputable section
namespace RDS.Chord
open Filter Matrix
variable {K A : Type} [Field K] [CharZero K] {k : ℕ} {U : GeneralTuples A}

/-- Intersection data for one algebraic equivalence class. The top
intersection is computed as the length of any proper intersection.
For non-Cartier exceptional parameters, the predicate 'member' can be false. -/
structure Numerical (D : Moving.Family K A U k) where
  Curve : Type
  point : Curve → D.Y
  deg : Curve → ℤ
  member : A → Prop
  genericMember : ∀ᶠ a in U.generic 1, member (a 0)
  avoid : ∀ x, ∀ᶠ a in U.generic 1, ¬ D.D x (a 0)
  effective : ∀ C a, member a → ¬ D.D (point C) a → 0 ≤ deg C
  top : ℤ
  lazarsfeld : (∀ C, 0 ≤ deg C) → 0 < top → D.big

variable {D : Moving.Family K A U k}

omit [CharZero K] in
theorem Numerical.nef (N : Numerical D) (C : N.Curve) : 0 ≤ N.deg C := by
  letI := U.proper 1
  obtain ⟨a,h,ha⟩ := (N.genericMember.and (N.avoid (N.point C))).exists
  exact N.effective C _ h ha

/-- The simple locus of an effective divisor agrees with its reduced
odd part. Smoothness and étaleness are tested after field extension. -/
structure Intersection (N : Numerical D) (J : JetChart K k) where
  localData : Vec J.R k → LocalFactors J.E k
  value : ∀ a, J.original a = (localData a).ev (localData a).full
  deriv : ∀ a j, J.jac a j = (localData a).diff j (localData a).full
  etale : (Fin k → Vec J.R k) → Prop
  criterion : ∀ a, (∀ i, (localData (a i)).ev (localData (a i)).oddPart = 0) →
    (Matrix.of fun i => fun j => (localData (a i)).diff j (localData (a i)).oddPart).det ≠ 0 → etale a
  dominant : Prop
  openImage : ∀ a, etale a → dominant
  dim : ℕ
  fiberBound : dim ≤ k + k*(k-1)
  length : (Fin k → A) → ℕ
  proper : (Fin k → A) → Prop
  genericFiber : dominant → dim ≤ k*k →
    ∀ᶠ a in U.generic k, proper a ∧ 0 < length a
  intersectionNumber : ∀ a, (∀ i, N.member (a i)) → proper a → N.top = (length a : ℤ)

omit [CharZero K] in
theorem Intersection.odd_transverse {N : Numerical D} {J : JetChart K k}
    (I : Intersection N J) (a : Fin k → Vec J.R k) (ha : ∀ i, J.original (a i) = 0)
    (hd : (Matrix.of fun i => J.jac (a i)).det ≠ 0) : I.etale a := by
  let P := fun i => I.localData (a i)
  let c := fun i => (P i).ev ((P i).u.val * (P i).half ^ 2)
  have ht (i) : (P i).ev (P i).oddPart = 0 ∧ ∀ j,
      J.jac (a i) j = c i * (P i).diff j (P i).oddPart := by
    have hv : (P i).ev (P i).full = 0 := (I.value _).symm.trans (ha i)
    obtain ⟨j,hj⟩ := nonzero_row hd i
    change J.jac (a i) j ≠ 0 at hj
    rw [I.deriv] at hj
    obtain ⟨hz,he⟩ := (P i).transverse hv ⟨j,hj⟩
    exact ⟨hz,fun l => (I.deriv _ _).trans (he l)⟩
  apply I.criterion a (fun i => (ht i).1)
  have he : (Matrix.of fun i => J.jac (a i)) =
      diagonal c * (Matrix.of fun i j => (P i).diff j (P i).oddPart) := by
    ext i j
    rw [diagonal_mul]
    exact (ht i).2 j
  rw [he,det_mul] at hd
  exact right_ne_zero_of_mul hd

theorem positive_top (N : Numerical D) (J : JetChart K k) [CharZero J.E]
    (I : Intersection N J) (hk : 2 ≤ k) (z : K) (hz : z^2 = -1) : 0 < N.top := by
  obtain ⟨a,ha,hd⟩ := transverse_arcs J hk z hz
  have het := I.odd_transverse a ha hd
  have hdim : I.dim ≤ k*k := by
    apply I.fiberBound.trans
    rw [Nat.mul_sub,mul_one]
    have := Nat.mul_le_mul_left k (show 1 ≤ k by omega)
    omega
  letI := U.proper k
  obtain ⟨b,⟨hb,hn⟩,hm⟩ :=
    ((I.genericFiber (I.openImage a het) hdim).and (U.each _ N.genericMember k)).exists
  rw [I.intersectionNumber b hm hb]
  exact_mod_cast hn

theorem big_odd (N : Numerical D) (J : JetChart K k) [CharZero J.E]
    (I : Intersection N J) (hk : 2 ≤ k) (z : K) (hz : z^2 = -1) : D.big :=
  N.lazarsfeld N.nef (positive_top N J I hk z hz)

/-- Multiplicity at a general vertical prime. The finite boundary
is avoided separately. The fibers of the distinct horizontal components
are generically reduced and pairwise disjoint at their generic points. -/
structure Branch (D : Moving.Family K A U k) where
  Boundary : Type
  [finite : Finite Boundary]
  point : Boundary → D.Y
  H : D.Y → A → Prop
  proper : ∀ x, ∀ᶠ a in U.generic 1, ¬ H x (a 0)
  Part : Type
  mult : Part → ℕ
  [parts : Fintype Part]
  FiberPrime : A → Type
  coeff : ∀ a, FiberPrime a → Part → ℕ
  reduced : ∀ᶠ a in U.generic 1, ∀ p j, coeff (a 0) p j ≠ 0 → coeff (a 0) p j = 1
  separate : ∀ᶠ a in U.generic 1, ∀ p i j, coeff (a 0) p i ≠ 0 → coeff (a 0) p j ≠ 0 → i = j
  boundary : ∀ a, FiberPrime a → ℕ
  boundary_support : ∀ a p, boundary a p ≠ 0 → ∃ b, H (point b) a

attribute [instance] Branch.parts

def Branch.Prime (B : Branch D) (a : A) :=
  {p : B.FiberPrime a // ∃ j, B.coeff a p j ≠ 0 ∧ Odd (B.mult j)}

def Branch.order (B : Branch D) (a : A) (p : B.Prime a) : ℕ :=
  B.boundary a p.val + ∑ j, B.mult j * B.coeff a p.val j

attribute [instance] Branch.finite

omit [CharZero K] in
theorem Branch.odd (B : Branch D) :
    ∀ᶠ a in U.generic 1, ∀ p, Odd (B.order (a 0) p) := by
  have avoid : ∀ᶠ a in U.generic 1, ∀ b, ¬ B.H (B.point b) (a 0) :=
    eventually_all.mpr fun b => B.proper _
  filter_upwards [avoid,B.reduced,B.separate] with a ha hr hs p
  obtain ⟨j,hj,ho⟩ := p.property
  have hz : B.boundary (a 0) p.val = 0 := by
    by_contra hn
    obtain ⟨b,hb⟩ := B.boundary_support _ _ hn
    exact ha b hb
  unfold Branch.order
  rw [hz,zero_add,Finset.sum_eq_single j]
  · rwa [hr _ _ hj,mul_one]
  · intro l _ hl
    have hzero : B.coeff (a 0) p.val l = 0 :=
      Classical.byContradiction fun h => hl (hs _ _ _ h hj)
    rw [hzero,mul_zero]
  · simp

def SquarePullback (B : Branch D) {m : ℕ} (a : Fin m → A) (Z : Moving.Source k) :=
  ∀ F, (Z.loc F).active.Nonempty → (Z.loc F).divisorial →
    0 < (Z.loc F).index ∧ ∃ (i : Fin m) (p : B.Prime (a i)) (r : ℕ),
      (Z.loc F).index * B.order (a i) p = 2*r

omit [CharZero K] in
theorem ramification (B : Branch D) {m : ℕ} {a : Fin m → A}
    (h : ∀ i p, Odd (B.order (a i) p)) {Z : Moving.Source k}
    (hs : SquarePullback B a Z) : Z.ramified := by
  intro F hn hd
  obtain ⟨hp,i,p,r,he⟩ := hs F hn hd
  obtain ⟨u,hu⟩ := even_ramification_of_odd_order he (h i p)
  omega

/-- Geometric theorem, stated for all smooth models in the family
with the square pullback identities. -/
theorem theorem_3_1 (N : Numerical D) (J : JetChart K k) [CharZero J.E]
    (I : Intersection N J) (B : Branch D) (hk : 2 ≤ k) (z : K) (hz : z^2 = -1) :
    ∀ᶠ m in atTop, ∀ᶠ a in U.generic m,
      ∀ Z, D.cover m a Z → SquarePullback B a Z → Z.generalType := by
  filter_upwards [Moving.proposition_2_1 D hk (big_odd N J I hk z hz)] with m h
  filter_upwards [h,U.each (fun x => ∀ p, Odd (B.order x p)) B.odd m] with a ha ho
  exact fun Z hc hs => ha Z hc (ramification B ho hs)

end RDS.Chord


