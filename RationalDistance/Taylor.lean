import RationalDistance.PolarKernel

/-! Computation of the first-variable derivatives. The coefficient
of degree one is specified by an identity valid for every scalar. -/
noncomputable section
namespace RDS.Chord
open Matrix MvPolynomial
variable {K L : Type} [Field K] [Field L] {k d : ℕ}
    {G : Gram K d} {T : Vec K k →ₗ[K] Vec K d} {f : K →+* L}

theorem quad_expansion (H : Gram L d) (hs : ∀ i j, H i j = H j i)
    (x v : Vec L d) (s : L) :
    quad H (x + s • v) =
      quad H x + s * (2 * (v ⬝ᵥ H *ᵥ x)) + s^2 * quad H v := by
  simp only [quad,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [polar H hs x v]
  ring

namespace Parameters
variable (B : TangentFrame G T f) (P : Parameters L k d B.combine)

def constants : K →+* P.E := P.incl.comp (P.lift.comp f)
def center (p : Vec K d) : Vec P.E d := constants B P ∘ p
def delta (y : Vec P.R k) : Vec P.E d := P.t • (P.incl ∘ P.series y)
def arc (p : Vec K d) (y : Vec P.R k) : Vec P.E d := center B P p + delta B P y
def axis (i : Fin k) : Vec P.E d := P.incl ∘ P.lift ∘ B.direction i

theorem atCenter (p : Vec K d) (y : Vec P.R k) :
    value (distanceKernel G) (constants B P) (center B P p) (arc B P p y) =
      (jet B P).original y := by
  rw [value_distance,arc,sub_add_cancel_left,quad_neg]
  rfl

theorem jacobian (i : Fin k) (y : Vec P.R k) :
    2 * (axis B P i ⬝ᵥ (G.map (constants B P)) *ᵥ (-delta B P y)) =
      (jet B P).jac y i := by
  have eq : P.incl (scaled B P y i) =
      axis B P i ⬝ᵥ (G.map (constants B P)) *ᵥ (P.incl ∘ P.series y) := by
    rw [scaled,RingHom.map_dotProduct]
    exact congrArg (dotProduct _) (funext (P.incl.map_mulVec _ _))
  change _ = -2 * (P.incl (scaled B P y i) * P.t)
  rw [eq,delta,mulVec_neg,mulVec_smul,dotProduct_neg,dotProduct_smul,smul_eq_mul]
  ring

/-- Polynomial test for the differential of a kernel, on a normalized
formal parameter chart. -/
def Equation (p : Vec K d) (Q : Poly K (d+d)) : Prop :=
  (∀ y, value Q (constants B P) (center B P p) (arc B P p y) = (jet B P).original y) ∧
  ∀ y i, ∃ b : P.E, ∀ s : P.E, value Q (constants B P)
    (center B P p + s • axis B P i) (arc B P p y) =
    (show P.E from (jet B P).original y) + s * (show P.E from (jet B P).jac y i) + s^2*b

theorem chord_equation (p : Vec K d) (hs : ∀ i j, G i j = G j i) :
    Equation B P p (distanceKernel G) := by
  refine ⟨atCenter B P p,fun y i => ⟨quad (G.map (constants B P)) (axis B P i),fun s => ?_⟩⟩
  have h : ∀ i j, G.map (constants B P) i j = G.map (constants B P) j i :=
    fun i j => congrArg (constants B P) (hs i j)
  have hd : center B P p + s • axis B P i - arc B P p y =
      -delta B P y + s • axis B P i := by unfold arc; abel
  rw [value_distance,hd,quad_expansion _ h,jacobian,quad_neg]
  rfl

end Parameters
end RDS.Chord


