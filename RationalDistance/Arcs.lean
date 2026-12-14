import RationalDistance.Isotropic

/-! The formal tangent calculation for an ordinary quadratic singularity. -/
noncomputable section
namespace RDS.Chord
open Matrix
variable {L : Type} [Field L] [CharZero L] {k : ℕ}

/-- Local coordinates after blowing up the diagonal. In this chart the
equation is t² times the strict transform. The residue map specializes
at t=0, and the generic point is evaluated in the fraction field. -/
structure JetChart (L : Type) [Field L] (k : ℕ) where
  R : Type
  [ring : CommRing R]
  E : Type
  [field : Field E]
  res : R →+* L
  incl : R →+* E
  injective : Function.Injective incl
  t : E
  tne : t ≠ 0
  strict : Vec R k → R
  original : Vec R k → E
  factor : ∀ x, original x = t^2 * incl (strict x)
  special : Vec L k → L
  quad : ∀ x, special x = x ⬝ᵥ x
  deriv : Vec L k → Vec L k
  diff : ∀ x i, deriv x i = 2*x i
  implicit : ∀ x, special x = 0 → (∃ i, deriv x i ≠ 0) →
    ∃ y, res ∘ y = x ∧ strict y = 0
  scaled : Vec R k → Vec R k
  linear : ∀ y, res ∘ scaled y = res ∘ y
  jac : Vec R k → Vec E k
  gradient : ∀ y i, jac y i = (-2*t)*incl (scaled y i)

attribute [instance] JetChart.ring JetChart.field

theorem transverse_arcs (C : JetChart L k) (hk : 2 ≤ k) (z : L) (hz : z^2 = -1)
    [CharZero C.E] :
    ∃ a : Fin k → Vec C.R k, (∀ i, C.original (a i) = 0) ∧
      (Matrix.of fun i => C.jac (a i)).det ≠ 0 := by
  obtain ⟨U,hu,hiso⟩ := isotropic_basis hk z hz
  have lift (i : Fin k) : ∃ y, C.res ∘ y = U i ∧ C.strict y = 0 := by
    apply C.implicit
    · rw [C.quad,hiso]
    obtain ⟨j,hj⟩ := nonzero_row hu i
    exact ⟨j,by rw [C.diff]; exact mul_ne_zero two_ne_zero hj⟩
  choose a ha hzero using lift
  refine ⟨a,fun i => by rw [C.factor,hzero,map_zero,mul_zero],?_⟩
  let D : Gram C.R k := of fun i => C.scaled (a i)
  have hd : C.res.mapMatrix D = U := by
    ext i j
    exact congrFun ((C.linear (a i)).trans (ha i)) j
  have h : (of fun i => C.jac (a i)) = (-2*C.t) • C.incl.mapMatrix D := by
    ext i j
    exact C.gradient (a i) j
  rw [h]
  apply leading_term C.res C.incl C.injective D _ (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) C.tne)
  rwa [hd]

end RDS.Chord

