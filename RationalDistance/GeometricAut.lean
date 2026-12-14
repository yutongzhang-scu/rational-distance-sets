import RationalDistance.CurveModels

/-! From automorphisms of function fields to the two elementary
abelian group estimates. The inputs concern the whole automorphism
group and make no reference to a prescribed sign action. -/
noncomputable section
namespace RDS
variable {K E : Type} [Field K] [Field E] [Algebra K E] {r : ℕ}

abbrev FieldAut (K E : Type) [Field K] [Field E] [Algebra K E] := E ≃ₐ[K] E

/-- Automorphisms of the function field act faithfully on the geometric
points of the unique smooth complete curve. Use inverse pullback. -/
structure GeometricAut (K E : Type) [Field K] [Field E] [Algebra K E] where
  X : Type
  ρ : FieldAut K E →* Equiv.Perm X
  faithful : Function.Injective ρ

variable (s : AlgebraSigns K E r) (A : GeometricAut K E)

theorem AlgebraSigns.invol (i) : s.act i * s.act i = 1 := by
  ext x
  exact s.twice i x

theorem AlgebraSigns.comm (i j) : s.act i * s.act j = s.act j * s.act i := by
  ext x
  exact s.commute i j x

def GeometricAut.restrict : Involutions A.X r where
  act i := A.ρ (s.act i)
  faithful := fun _ _ h => s.faithful (A.faithful (Equiv.ext fun x => congrFun h x))
  twice := by
    intro i x
    change (A.ρ (s.act i) * A.ρ (s.act i)) x = x
    rw [← map_mul,s.invol,map_one]
    rfl
  commute := by
    intro i j x
    change (A.ρ (s.act i) * A.ρ (s.act j)) x = (A.ρ (s.act j) * A.ρ (s.act i)) x
    rw [← map_mul,← map_mul,s.comm]

/-- Fixed points on the projective line and the tame tangent character.
The kernel of this character has no elements of order two in
characteristic zero. -/
structure RationalAut (K E : Type) [Field K] [Field E] [Algebra K E]
    extends GeometricAut K E where
  fixedPoints : ∀ σ, σ * σ = 1 → σ ≠ 1 → ∃ a b, ∀ x, ρ σ x = x ↔ x = a ∨ x = b
  L : Type
  [field : Field L]
  d : X → FieldAut K E → L
  one : ∀ x, d x 1 = 1
  chain : ∀ x σ τ, ρ σ x = x → ρ τ x = x → d x (σ*τ) = d x σ * d x τ
  tame : ∀ x σ, ρ σ x = x → σ*σ = 1 → d x σ = 1 → σ = 1

attribute [instance] RationalAut.field

theorem AlgebraSigns.pairInvol (i j) : (s.act i * s.act j) * (s.act i * s.act j) = 1 := by
  rw [mul_assoc,← mul_assoc (s.act j),s.comm j i,mul_assoc (s.act i) (s.act j),
    s.invol,mul_one,s.invol]

def RationalAut.conic (C : RationalAut K E) (s : AlgebraSigns K E r) : ConicAction r where
  X := C.X
  T := C.restrict s
  fixed := by
    intro i h
    apply C.fixedPoints _ (s.invol i)
    intro he
    apply h
    change ⇑(C.ρ (s.act i)) = id
    rw [he,map_one]
    rfl
  tangent := by
    classical
    intro a b
    by_cases h : ∃ l, C.ρ (s.act l) a = b
    · obtain ⟨l,hl⟩ := h
      let t := fun i => s.act l * s.act i
      have fixes (i) (hi : C.ρ (s.act i) a = b) : C.ρ (t i) a = a := by
        rw [show t i = _ from rfl, map_mul,Equiv.Perm.mul_apply,hi,← hl]
        exact (C.restrict s).twice l a
      have sign (i) (hi : C.ρ (s.act i) a = b) : C.d a (t i) = 1 ∨ C.d a (t i) = -1 := by
        apply sq_eq_one_iff.mp
        rw [sq,← C.chain a _ _ (fixes i hi) (fixes i hi),s.pairInvol,C.one]
      refine ⟨fun i => decide (C.d a (t i) = 1),?_⟩
      intro i j hi hj he
      have hm : C.d a (t i) * C.d a (t j) = 1 := by
        rcases sign i hi with h₁|h₁ <;> rcases sign j hj with h₂|h₂ <;>
          simp [h₁,h₂] at he ⊢ <;> simp_all
      have heq : t i * t j = s.act i * s.act j := by
        unfold t
        rw [s.comm l i,mul_assoc,← mul_assoc (s.act l),s.invol,one_mul]
      have hinv : t i * t j * (t i * t j) = 1 := by rw [heq,s.pairInvol]
      have hx : C.ρ (t i * t j) a = a := by
        rw [map_mul,Equiv.Perm.mul_apply,fixes j hj,fixes i hi]
      have hh := C.tame a _ hx hinv ((C.chain a _ _ (fixes i hi) (fixes j hj)).trans hm)
      rw [heq] at hh
      exact s.faithful (mul_right_cancel (hh.trans (s.invol j).symm))
    exact ⟨fun _ => false,fun i _ hi _ _ => (h ⟨i,hi⟩).elim⟩

end RDS
