import RationalDistance.GeometricAut

/-! The origin-preserving part of an elliptic involution is ±1.
Use rigidity, surjectivity of nonzero endomorphisms, and the degree
of multiplication by two. -/
noncomputable section
namespace RDS
variable {K E : Type} [Field K] [Field E] [Algebra K E] {r : ℕ}

structure GenusOneAut (K E : Type) [Field K] [Field E] [Algebra K E]
    extends GeometricAut K E where
  [group : AddCommGroup X]
  linear : FieldAut K E → X →+ X
  rigidity : ∀ σ x, ρ σ x = ρ σ 0 + linear σ x
  isogeny : ∀ σ, (∃ x, linear σ x + x ≠ 0) →
    Function.Surjective (fun x => linear σ x + x)
  twoTorsion : Nonempty ({x : X // x+x = 0} ↪ Fin 4)

attribute [instance] GenusOneAut.group

namespace GenusOneAut
variable (C : GenusOneAut K E)

theorem involution {σ : FieldAut K E} (h : σ*σ = 1) (x : C.X) :
    C.linear σ (C.linear σ x) = x := by
  have he (y : C.X) : C.ρ σ (C.ρ σ y) = y := by
    change (C.ρ σ * C.ρ σ) y = y
    rw [← map_mul,h,map_one]
    rfl
  have hz : C.ρ σ 0 + C.linear σ (C.ρ σ 0) = 0 :=
    (C.rigidity σ _).symm.trans (he _)
  have hh := he x
  rw [C.rigidity σ (C.ρ σ x),C.rigidity σ x,map_add,← add_assoc,hz,zero_add] at hh
  exact hh

theorem dichotomy {σ : FieldAut K E} (h : σ*σ = 1) :
    ∃ b : Bool, ∀ x, C.linear σ x = if b then -x else x := by
  by_cases hn : ∃ x, C.linear σ x + x ≠ 0
  · refine ⟨false,fun x => ?_⟩
    obtain ⟨y,rfl⟩ := C.isogeny _ hn x
    simp only [map_add,C.involution h,add_comm]
    rfl
  push_neg at hn
  exact ⟨true, fun x => eq_neg_of_add_eq_zero_left (hn x)⟩

theorem fiber (a : C.X) : Nonempty ({x : C.X // x+x = a} ↪ Fin 4) := by
  classical
  by_cases h : ∃ y : C.X, y+y = a
  · obtain ⟨y,hy⟩ := h
    obtain ⟨j⟩ := C.twoTorsion
    have hz (x : {x : C.X // x+x = a}) : (x.val-y) + (x.val-y) = 0 := by
      rw [sub_add_sub_comm,x.property,hy,sub_self]
    exact ⟨(⟨fun x => ⟨x.val-y,hz x⟩, fun _ _ he =>
      Subtype.ext (sub_left_inj.mp (congrArg Subtype.val he))⟩ :
      {x : C.X // x+x = a} ↪ {x : C.X // x+x = 0}).trans j⟩
  exact ⟨⟨fun x => (h ⟨x,x.property⟩).elim,fun x _ _ => (h ⟨x,x.property⟩).elim⟩⟩

include C in
theorem elliptic (s : AlgebraSigns K E r) : Nonempty (EllipticAction r) := by
  choose b hb using fun i => C.dichotomy (s.invol i)
  refine ⟨⟨C.X,C.restrict s,b,?_,C.fiber⟩⟩
  intro i x
  exact (C.rigidity (s.act i) x).trans (congrArg (C.ρ (s.act i) 0 + ·) (hb i x))

end GenusOneAut
end RDS
