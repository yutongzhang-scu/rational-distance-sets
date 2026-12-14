import RationalDistance.GraphClosure

/-! Classical smooth projective and Cartier divisor input, for arbitrary
bihomogeneous forms of bidegree (1,1). There are no conditions on the
signature of a pairing, on its base locus, or on the orders of components. -/
noncomputable section
namespace RDS.Chord
open MvPolynomial Birational
variable {K L E : Type} [Field K] [Field L] [Field E] [Algebra K L] {d k : ℕ}
    {I : Ideal (Poly K d)} {X : Set (Vec L d)} {h : Poly K d}

local instance ff {X : Set (Vec L d)} (hp : PrimeEquations X) :
    Field (FunctionField hp) := by
  letI := hp.isPrime
  exact inferInstanceAs (Field (FractionRing (CoordRing X)))

/-- For the resolution of the closure of a graph, take representatives
in the linear span. Work on the smooth model and its square, with
standard divisor calculus for all ordinary hyperplane products. -/
structure ProjectiveModel (I : Ideal (Poly K d)) (h : Poly K d)
    (hp : PrimeEquations X) (k : ℕ) where
  Y : Birational.Model L (FunctionField hp) k
  positivity : Y.Positivity
  tame : Y.Tame
  rep : Y.Point → Ambient L d
  valid : ∀ x, rep x ≠ 0
  span : ∀ x, rep x ∈ Submodule.span L (graph h (algebraMap K L) '' X)
  surj : ∀ p ∈ X, ∃ x, ∃ c : L, c ≠ 0 ∧ rep x = c • graph h (algebraMap K L) p
  cartier : ∀ (F : Ambient L d →ₗ[L] Ambient L d →ₗ[L] L) (Q : Poly L (d+d)),
    (∀ x y, F (graph h (algebraMap K L) x) (graph h (algebraMap K L) y) =
      eval (Fin.append x y) Q) →
    let H := fun x a => F (rep x) (graph h (algebraMap K L) a)
    (∃ x a, a ∈ X ∧ H x a ≠ 0) →
    ∀ (p : Vec K d) (S : SmoothAt I p k) (E : Type) [Field E] (l : L →+* E)
      (b : Module.Basis (Fin k) K (Vec K k)) (c : Fin k → L), (∀ i, c i ≠ 0) →
    ∀ (B : Type) (a : B → Vec E d),
      let e := l.comp (algebraMap K L)
      (∀ y, Specializes I p e (a y)) →
      ∀ g : B → Vec E k, (∀ y i, linearTerm Q l (e ∘ p) (a y)
        (l ∘ (c i • (algebraMap K L ∘ S.T (b i)))) (g y i)) →
      Nonempty (SectionData Y (zGeneral hp) H
        (fun a => asFunction hp (slice Q (RingHom.id L) a))
        (fun y => value Q l (e ∘ p) (a y)) g)

/-- Existence on a smooth projective model, in the numerical and local
coordinates of the library. See docs/ASSUMPTIONS.md for the individual
classical theorems represented together in this dependent structure. -/
def ProjectiveCalculus (K L : Type) [Field K] [Field L] [Algebra K L] : Prop :=
  ∀ (d k : ℕ), 2 ≤ k → ∀ I : Ideal (Poly K d), I.IsPrime → Canonical.GeomPrime I →
    Algebra.trdeg K (Poly K d ⧸ I) = (k : Cardinal) →
    ∀ (X : Set (Vec L d)) (hp : PrimeEquations X),
      equations X = Ideal.map (MvPolynomial.map (algebraMap K L)) I →
    ∀ h : Poly K d, Nonempty (ProjectiveModel I h hp k)

omit [Algebra K L] in
lemma slice_map (Q : Poly K (d+d)) (e : K →+* L) (a : Vec L d) :
    slice (MvPolynomial.map e Q) (RingHom.id L) a = slice Q e a := by
  unfold slice
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp => rw [map_mul,map_mul,hp,map_mul,map_X];simp

omit [Algebra K L] in
lemma value_map (Q : Poly K (d+d)) (e : K →+* L) (l : L →+* E) (x y : Vec E d) :
    value (MvPolynomial.map e Q) l x y = value Q (l.comp e) x y := eval₂_map _ _ _ _

theorem resolution_at [Infinite K] (cal : ProjectiveCalculus K L)
    (hk : 2 ≤ k) (hi : I.IsPrime) (hgi : Canonical.GeomPrime I)
    (hd : Algebra.trdeg K (Poly K d ⧸ I) = (k : Cardinal)) (hp : PrimeEquations X)
    (he : equations X = Ideal.map (MvPolynomial.map (algebraMap K L)) I)
    (h : Poly K d) :
    Nonempty (Resolved I h hp k) := by
  obtain ⟨Y⟩ := cal _ _ hk _ hi hgi hd _ hp he h
  obtain ⟨p,hp⟩ := hp.nonempty
  obtain ⟨x,_⟩ := Y.surj p hp
  refine ⟨⟨Y.Y,⟨x⟩,Y.positivity,Y.tame,Y.rep,Y.valid,
    fun y => linear_graph_span he (Y.span y),?_⟩⟩
  intro s hn q T E _ l b c hc B a e ha g hg
  have eq (u v) : s.B (graph h (algebraMap K L) u) (graph h (algebraMap K L) v) =
      eval (Fin.append u v) (MvPolynomial.map (algebraMap K L) s.P) := by
    rw [eval_map,s.equation]
    rfl
  have hlin (y i) : linearTerm (MvPolynomial.map (algebraMap K L) s.P) l (e ∘ q) (a y)
      (l ∘ (c i • (algebraMap K L ∘ T.T (b i)))) (g y i) := by
    simpa only [linearTerm,value_map] using hg y i
  have D := Y.cartier s.B _ eq hn q T E l b c hc B a ha g hlin
  simp only [slice_map,value_map] at D
  exact D

theorem ProjectiveCalculus.resolution [Infinite K] (cal : ProjectiveCalculus K L) :
    ResolutionFacts K L := by
  intro n r hr I hi hgi hd X hp he h
  exact resolution_at cal hr hi hgi hd hp he h

end RDS.Chord
