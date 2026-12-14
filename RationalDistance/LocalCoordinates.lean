import RationalDistance.Tangent
import RationalDistance.Arcs

/-! The strict transform and its gradient in smooth parameters.
All expressions before specialization are computed in a coefficient
ring R with a residue map and an injection into a field of arcs. -/
noncomputable section
namespace RDS.Chord
open Matrix Finset
variable {K L : Type} [Field K] [Field L] {d k : ℕ}
    {G : Gram K d} {T : Vec K k →ₗ[K] Vec K d} {f : K →+* L}

namespace TangentFrame

def direction (B : TangentFrame G T f) (i : Fin k) := B.scale i • (f ∘ T (B.basis i))
def combine (B : TangentFrame G T f) (x : Vec L k) := ∑ i, x i • B.direction i

lemma projection (B : TangentFrame G T f) (x : Vec L k) (i : Fin k) :
    B.direction i ⬝ᵥ G.map f *ᵥ B.combine x = x i := by
  have ho (j : Fin k) : B.direction i ⬝ᵥ G.map f *ᵥ B.direction j =
      if i = j then 1 else 0 := B.orthogonal i j
  simp [combine,mulVec_sum,dotProduct_sum,mulVec_smul,dotProduct_smul,ho]

lemma tangent_quad (B : TangentFrame G T f) (x : Vec L k) :
    quad (G.map f) (B.combine x) = x ⬝ᵥ x := by
  unfold quad
  conv_lhs => lhs; unfold combine
  rw [sum_dotProduct]
  simp only [smul_dotProduct,projection,smul_eq_mul]
  rfl

end TangentFrame

def gramValue {R : Type} [CommRing R] (H : Gram R d) (x : Vec R d) : R :=
  x ⬝ᵥ H *ᵥ x

lemma map_gram {R E : Type} [CommRing R] [CommRing E] (g : R →+* E)
    (H : Gram R d) (x : Vec R d) :
    g (gramValue H x) = gramValue (H.map g) (g ∘ x) := by
  rw [gramValue,gramValue,RingHom.map_dotProduct]
  exact congrArg (dotProduct _) (funext (g.map_mulVec H x))

/-- Parameters for a general smooth germ. The final field is the
implicit-function theorem for a hypersurface in the parameter space,
using the coefficient of the linear term along one coordinate line. -/
structure Parameters (L : Type) [Field L] (k d : ℕ) (v : Vec L k → Vec L d) where
  R : Type
  [ring : CommRing R]
  E : Type
  [field : Field E]
  [char : CharZero E]
  lift : L →+* R
  res : R →+* L
  retract : ∀ z, res (lift z) = z
  incl : R →+* E
  injective : Function.Injective incl
  t : E
  tne : t ≠ 0
  series : Vec R k → Vec R d
  expansion : ∀ y, res ∘ series y = v (res ∘ y)
  hensel : ∀ (H : Gram L d) (x : Vec L k), quad H (v x) = 0 →
    (∃ (i : Fin k) (a b : L), a ≠ 0 ∧ ∀ s : L,
      quad H (v (x + Pi.single i s)) = s*a + s^2*b) →
    ∃ y, res ∘ y = x ∧ gramValue (H.map lift) (series y) = 0

attribute [instance] Parameters.ring Parameters.field Parameters.char

lemma perturb (x : Vec L k) (i : Fin k) (s : L) :
    (x + Pi.single i s) ⬝ᵥ (x + Pi.single i s) =
      x ⬝ᵥ x + s*(2*x i) + s^2 := by
  simp [add_dotProduct,dotProduct_add]
  ring

namespace Parameters
variable (B : TangentFrame G T f) (P : Parameters L k d B.combine)

def scaled (y : Vec P.R k) (i : Fin k) : P.R :=
  (P.lift ∘ B.direction i) ⬝ᵥ ((G.map f).map P.lift) *ᵥ P.series y

lemma leading (y : Vec P.R k) : P.res ∘ scaled B P y = P.res ∘ y := by
  funext i
  change P.res (scaled B P y i) = _
  rw [scaled,RingHom.map_dotProduct]
  have hd : P.res ∘ (P.lift ∘ B.direction i) = B.direction i :=
    funext fun _ => P.retract _
  have hg : ((G.map f).map P.lift).map P.res = G.map f := Matrix.ext fun _ _ => P.retract _
  have hm : P.res ∘ (((G.map f).map P.lift) *ᵥ P.series y) =
      ((G.map f).map P.lift).map P.res *ᵥ (P.res ∘ P.series y) :=
    funext (P.res.map_mulVec _ _)
  rw [hd,hm,hg,P.expansion,B.projection]

def jet : JetChart L k where
  R := P.R
  E := P.E
  res := P.res
  incl := P.incl
  injective := P.injective
  t := P.t
  tne := P.tne
  strict y := gramValue ((G.map f).map P.lift) (P.series y)
  original y := quad (((G.map f).map P.lift).map P.incl) (P.t • (P.incl ∘ P.series y))
  factor := by
    intro y
    rw [quad_smul,map_gram]
    rfl
  special x := quad (G.map f) (B.combine x)
  quad := B.tangent_quad
  deriv x i := 2*x i
  diff := fun _ _ => rfl
  implicit := by
    intro x hx hn
    apply P.hensel _ x hx
    obtain ⟨i,hi⟩ := hn
    refine ⟨i,2*x i,1,hi,fun s => ?_⟩
    rw [B.tangent_quad,perturb,← B.tangent_quad,hx,zero_add,mul_one]
  scaled := scaled B P
  linear := leading B P
  jac y i := -2 * (P.incl (scaled B P y i) * P.t)
  gradient := fun _ _ => by ring

end Parameters
end RDS.Chord


