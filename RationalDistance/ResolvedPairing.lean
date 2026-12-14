import RationalDistance.SmoothGerms

/-! Resolution and intersection theory on the product. The choice of
a section and its differential is independent of all metric structure.
In particular there is no general-type or odd divisor input here. -/
noncomputable section
namespace RDS.Chord
open Birational MvPolynomial Filter
variable {K L : Type} [Field K] [Field L] [Algebra K L] {k d : ℕ}
    {I : Ideal (Poly K d)} {X : Set (Vec L d)} {h : Poly K d}

local instance fieldOfPrime {X : Set (Vec L d)} (hp : PrimeEquations X) :
    Field (FunctionField hp) := by
  letI := hp.isPrime
  exact inferInstanceAs (Field (FractionRing (CoordRing X)))

def pairingAt {P : Type} (rep : P → Ambient L d)
    (s : Kernel h (algebraMap K L)) (x : P) (a : Vec L d) :=
  s.B (rep x) (graph h (algebraMap K L) a)

/-- A resolution, with the usual numerical and valuative facts for
arbitrary Cartier divisors and finite extensions. Locally we only use
the rule for differentiating a section in a fixed trivialization. -/
structure Resolved (I : Ideal (Poly K d)) (h : Poly K d)
    (hp : PrimeEquations X) (k : ℕ) where
  Y : Birational.Model L (FunctionField hp) k
  inhabited : Nonempty Y.Point
  positivity : Y.Positivity
  tame : Y.Tame
  rep : Y.Point → Ambient L d
  valid : ∀ x, rep x ≠ 0
  linear : ∀ x, affineGraphSpan I h (rep x)
  sections : ∀ (s : Kernel h (algebraMap K L)),
    (∃ x a, a ∈ X ∧ pairingAt rep s x a ≠ 0) →
    ∀ (p : Vec K d) (S : SmoothAt I p k) (E : Type) [Field E] (l : L →+* E)
      (b : Module.Basis (Fin k) K (Vec K k)) (c : Fin k → L), (∀ i, c i ≠ 0) →
    ∀ (B : Type) (a : B → Vec E d),
      let e := l.comp (algebraMap K L)
      (∀ y, Specializes I p e (a y)) →
      ∀ g : B → Vec E k, (∀ y i, linearTerm s.P e (e ∘ p) (a y)
        (l ∘ (c i • (algebraMap K L ∘ S.T (b i)))) (g y i)) →
      Nonempty (SectionData Y (zGeneral hp) (pairingAt rep s)
        (fun a => asFunction hp (slice s.P (algebraMap K L) a))
        (fun y => value s.P e (e ∘ p) (a y)) g)

/-- The resolution and divisor facts for an arbitrary affine graph. -/
def ResolutionFacts (K L : Type) [Field K] [Field L] [Algebra K L] : Prop :=
  ∀ (d k : ℕ), 2 ≤ k → ∀ I : Ideal (Poly K d), I.IsPrime → Canonical.GeomPrime I →
    Algebra.trdeg K (Poly K d ⧸ I) = (k : Cardinal) →
    ∀ (X : Set (Vec L d)) (hp : PrimeEquations X),
      equations X = Ideal.map (MvPolynomial.map (algebraMap K L)) I →
    ∀ h : Poly K d, Nonempty (Resolved I h hp k)

def Resolved.rows {hp : PrimeEquations X} (M : Resolved I h hp k) :
    GraphRows I L h where
  Point := M.Y.Point
  rep := M.rep
  valid := M.valid
  linear := M.linear

variable [LinearOrder K] [IsStrictOrderedRing K] [CharZero L] [IsAlgClosed L]
    {G : Gram K d} {p : Vec K d}

omit [IsStrictOrderedRing K] [CharZero L] [IsAlgClosed L] in
theorem resolved_section (hg : Positive G) (S : SmoothAt I p k)
    {hp : PrimeEquations X} (M : Resolved I (distPoly G 0) hp k)
    (B : TangentFrame G S.T (algebraMap K L)) (P : Parameters L k d B.combine)
    (ha : ∀ y, Specializes I p (Parameters.constants B P) (Parameters.arc B P p y))
    (hn : Avoid (Y := M.Y) (zGeneral hp) (pairingAt M.rep
      (chordKernel G hg.1 (algebraMap K L)))) :
    Nonempty (SectionData M.Y (zGeneral hp)
      (pairingAt M.rep (chordKernel G hg.1 (algebraMap K L)))
      (fun a => asFunction hp (distPoly (G.map (algebraMap K L)) a))
      (Parameters.jet B P).original (Parameters.jet B P).jac) := by
  let s := chordKernel G hg.1 (algebraMap K L)
  obtain ⟨x⟩ := M.inhabited
  letI := (zGeneral hp).proper 1
  obtain ⟨a,ha',hx⟩ := ((zGeneral_mem hp 1).and (hn x)).exists
  have hj := Parameters.chord_equation B P p hg.1
  have ht (y i) : linearTerm s.P (Parameters.constants B P)
      (Parameters.center B P p) (Parameters.arc B P p y)
      (Parameters.axis B P i) ((Parameters.jet B P).jac y i) := by
    obtain ⟨c,hc⟩ := hj.2 y i
    refine ⟨c,fun u => ?_⟩
    change value (distanceKernel G) _ _ _ = value (distanceKernel G) _ _ _ + _ + _
    rw [hj.1]
    exact hc u
  have he := M.sections s ⟨x,a 0,ha' 0,hx⟩ p S P.E (P.incl.comp P.lift)
    B.basis B.scale B.nonzero (Vec P.R k) (Parameters.arc B P p) ha
    (Parameters.jet B P).jac ht
  have eq : (fun a => asFunction hp (slice s.P (algebraMap K L) a)) =
      (fun a => asFunction hp (distPoly (G.map (algebraMap K L)) a)) :=
    funext fun a => congrArg (asFunction hp) (slice_distance G (algebraMap K L) a)
  rw [eq] at he
  have ev : (Parameters.jet B P).original = (fun y => value s.P
      ((P.incl.comp P.lift).comp (algebraMap K L)) (Parameters.center B P p)
      (Parameters.arc B P p y)) := funext fun y => (hj.1 y).symm
  rw [ev]
  exact he

/-- Theorem 3.1 with its original quantifiers. The only point hypothesis is
a smooth rational point. The conclusion holds on a joint nonempty open
and for every dominating prime on the cover, over the geometric field. -/
theorem geometric_theorem_3_1 (form : FormalSmooth K L) (resol : ResolutionFacts K L)
    (hg : Positive G) (hi : I.IsPrime) (hgi : Canonical.GeomPrime I)
    (hk : 2 ≤ k) (hd : Algebra.trdeg K (Poly K d ⧸ I) = (k : Cardinal))
    (S : SmoothAt I p k) (hp : PrimeEquations X)
    (he : equations X = Ideal.map (MvPolynomial.map (algebraMap K L)) I) :
    GeometricCovers (G.map (algebraMap K L)) X hp := by
  obtain ⟨B⟩ := tangent_frame hg S.T S.immersion (algebraMap K L)
  obtain ⟨P,hP⟩ := form d k I p hi hd S B.basis B.scale B.nonzero
  obtain ⟨M⟩ := resol d k hk I hi hgi hd X hp he (distPoly G 0)
  have hb := basepoint_free hg (by omega : 0 < k) S.point hp he B P
    (fun y => (hP y).1) M.rows
  obtain ⟨D⟩ := resolved_section hg S M B P hP hb
  letI : CharZero (Parameters.jet B P).E := P.char
  exact affine_covers hp _ (Parameters.jet B P) hk M.Y M.positivity M.tame
    (pairingAt M.rep (chordKernel G hg.1 (algebraMap K L))) hb D

/-- Arithmetic application with the additional assumption of dense ground
points supplied by the vanishing ideal of the input set. -/
theorem distance_anchors (sm : GenericSmooth K) (form : FormalSmooth K L)
    (resol : ResolutionFacts K L) (bc : Canonical.GroundChange K) (hg : Positive G)
    (S : Set (Vec K d)) (hs : PrimeEquations S) (hd : ¬AlgebraicDimensionLEOne S) :
    ∃ (m : ℕ) (a : Fin m → S),
      AllLifts (Canonical.gt K) S (fun i => distPoly G (a i).val) := by
  obtain ⟨k,hk⟩ := trdeg_nat S
  obtain ⟨p,_,⟨T⟩⟩ := smooth_point sm hs hk
  have ht := lt_of_not_ge (mt (dimension_iff_trdeg S).mpr hd)
  rw [hk] at ht
  have hk' : 2 ≤ k := by exact_mod_cast ht
  let f := algebraMap K L
  exact geometric_anchors f bc hs (geometric_theorem_3_1 form resol hg
    hs.isPrime hs.geometric hk' hk T (prime_geometric f hs) (geometric_ideal f S))

theorem distance_dimension (sm : GenericSmooth K) (form : FormalSmooth K L)
    (resol : ResolutionFacts K L) (bc : Canonical.GroundChange K) (hg : Positive G)
    (bl : AffineBL (Canonical.gt K)) {S : Set (Vec K d)} (hc : Compatible G S) :
    AlgebraicDimensionLEOne S :=
  corollary_3_2 bl (fun T _ => distance_anchors sm form resol bc hg T) hc

end RDS.Chord
