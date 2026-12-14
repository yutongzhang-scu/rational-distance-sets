import RationalDistance.LocalCoordinates
import RationalDistance.Compare

/-! Hyperplane sections indexed by a graph in projective space.
The generic geometry below is parameterized by an arbitrary polynomial
on the product. Chord distance is one specialization. -/
noncomputable section
namespace RDS.Chord
open MvPolynomial Matrix Filter Set
variable {K L : Type} [Field K] [Field L] {d k : ℕ}

/-- Affine graph with an extra homogeneous coordinate. -/
def graph (h : Poly K d) (f : K →+* L) (x : Vec L d) : Ambient L d :=
  (1,x,eval₂ f x h)
def value (P : Poly K (d+d)) (f : K →+* L) (x y : Vec L d) :=
  eval₂ f (Fin.append x y) P

def distanceKernel (G : Gram K d) : Poly K (d+d) :=
  let v := fun i : Fin d => (X (Fin.castAdd d i) - X (Fin.natAdd d i) : Poly K (d+d))
  ∑ i, v i * ∑ j, C (G i j) * v j

lemma value_distance (G : Gram K d) (f : K →+* L) (x y : Vec L d) :
    value (distanceKernel G) f x y = quad (G.map f) (x-y) := by
  simp [value,distanceKernel,quad,Matrix.mulVec,dotProduct, -Fin.natAdd_eq_addNat]

lemma graph_quad (G : Gram K d) (f : K →+* L) (x : Vec L d) :
    graph (distPoly G 0) f x = w (G.map f) x := by
  simp [graph,w,distPoly,quad,Matrix.mulVec,dotProduct]

def bilinear (G : Gram L d) : Ambient L d →ₗ[L] Ambient L d →ₗ[L] L where
  toFun v :=
    { toFun := pair G v
      map_add' := by
        intro a b
        simp only [pair,Prod.fst_add,Prod.snd_add,mulVec_add,dotProduct_add]
        ring
      map_smul' := by
        intro c a
        simp only [pair,Prod.smul_fst,Prod.smul_snd,mulVec_smul,dotProduct_smul,
          smul_eq_mul,RingHom.id_apply]
        ring }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro v
    change pair G (a+b) v = pair G a v + pair G b v
    simp only [pair,Prod.fst_add,Prod.snd_add,add_dotProduct]
    ring
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro v
    change pair G (c • a) v = c * pair G a v
    simp only [pair,Prod.smul_fst,Prod.smul_snd,smul_dotProduct,smul_eq_mul]
    ring

/-- An affine equation and a symmetric projective pairing representing it. -/
structure Kernel (h : Poly K d) (f : K →+* L) where
  P : Poly K (d+d)
  sectionAt : Vec K d → Poly K d
  sectionFormula : ∀ x a, eval x (sectionAt a) = value P (RingHom.id K) x a
  B : Ambient L d →ₗ[L] Ambient L d →ₗ[L] L
  symm : ∀ v w, B v w = B w v
  equation : ∀ x y, B (graph h f x) (graph h f y) = value P f x y

def chordKernel (G : Gram K d) (hs : ∀ i j, G i j = G j i) (f : K →+* L) :
    Kernel (distPoly G 0) f where
  P := distanceKernel G
  sectionAt := distPoly G
  sectionFormula := by
    intro x a
    rw [eval_distPoly,value_distance]
    rfl
  B := bilinear (G.map f)
  symm := by
    intro u v
    change pair (G.map f) u v = pair (G.map f) v u
    unfold pair
    rw [polar (G.map f) (fun i j => congrArg f (hs i j)) u.2.1 v.2.1]
    ring
  equation := by
    intro x y
    rw [graph_quad,graph_quad,value_distance]
    exact distance _ (fun i j => congrArg f (hs i j)) _ _

variable [Algebra K L] {S : Set (Vec K d)} {h : Poly K d}

/-- A smooth projective model of the closure of a graph. We record
the representative of each geometric point, a smooth rational point,
and the differential of its affine chart. -/
structure GraphModel (S : Set (Vec K d)) (L : Type) [Field L] [Algebra K L]
    (h : Poly K d) (k : ℕ) where
  Y : Type
  rep : Y → Ambient L d
  nonzero : ∀ y, rep y ≠ 0
  span : ∀ y, rep y ∈ spanOver
    (Submodule.span K (graph h (RingHom.id K) '' S)) L
  p : Vec K d
  point : p ∈ S
  T : Vec K k →ₗ[K] Vec K d
  immersive : Function.Injective T

def FreeSection (X : GraphModel S L h k) (s : Kernel h (algebraMap K L))
    (U : GeneralTuples (Vec L d)) :=
  ∀ y, ∀ᶠ a in U.generic 1, s.B (X.rep y) (graph h (algebraMap K L) (a 0)) ≠ 0

theorem free_chord [LinearOrder K] [IsStrictOrderedRing K] {G : Gram K d}
    (hg : Positive G) (hi : S.Infinite) (hs : PrimeEquations S)
    (X : GraphModel S L (distPoly G 0) k) :
    FreeSection X (chordKernel G hg.1 (algebraMap K L))
      (zGeneral (prime_geometric (algebraMap K L) hs)) := by
  intro y
  have he : graph (distPoly G 0) (RingHom.id K) = w G :=
    funext (graph_quad _ _)
  have hw := X.span y
  rw [he] at hw
  filter_upwards [avoid_hyperplane hg hi hs _ (X.nonzero y) hw] with a ha
  rw [graph_quad]
  exact ha

end RDS.Chord


