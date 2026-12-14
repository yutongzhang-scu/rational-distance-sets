import RationalDistance.Projective
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Diagonalization of the tangent form. The ground-field tangent space
is equipped with its injective differential into affine space. -/
noncomputable section
namespace RDS.Chord
open Matrix LinearMap Module
variable {K L : Type} [Field K] [Field L] {k d : ℕ}

/-- An orthonormal basis after extension of constants, with each
direction the scalar multiple of a ground-field vector. -/
structure TangentFrame (G : Gram K d) (T : Vec K k →ₗ[K] Vec K d) (f : K →+* L) where
  basis : Basis (Fin k) K (Vec K k)
  scale : Fin k → L
  nonzero : ∀ i, scale i ≠ 0
  orthogonal : ∀ i j, (scale i • (f ∘ T (basis i))) ⬝ᵥ
    (G.map f) *ᵥ (scale j • (f ∘ T (basis j))) = if i = j then 1 else 0

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem tangent_frame [IsAlgClosed L] {G : Gram K d} (hg : Positive G)
    (T : Vec K k →ₗ[K] Vec K d) (ht : Function.Injective T) (f : K →+* L) :
    Nonempty (TangentFrame G T f) := by
  letI : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let B : LinearMap.BilinForm K (Vec K k) := (Matrix.toBilin' G).comp T T
  have hb (x y) : B x y = T x ⬝ᵥ G *ᵥ T y := by
    simp only [B,LinearMap.BilinForm.comp_apply,Matrix.toBilin'_apply']
  have hsym : LinearMap.IsSymm B := by
    constructor
    intro x y
    rw [hb,hb,polar G hg.1]
    rfl
  obtain ⟨v,hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsym
  let e : Fin (finrank K (Vec K k)) ≃ Fin k := finCongr (by simp [Vec])
  let b := v.reindex e
  have pos (i : Fin k) : f (B (b i) (b i)) ≠ 0 := by
    rw [hb]
    apply (map_ne_zero_iff f f.injective).mpr
    exact (hg.2 _ (fun h =>
      b.ne_zero i (ht (h.trans (map_zero T).symm)))).ne'
  choose s hs using fun i =>
    IsAlgClosed.exists_pow_nat_eq (f (B (b i) (b i)))⁻¹ (show 0 < 2 by decide)
  have hn (i) : s i ≠ 0 := fun h => (inv_ne_zero (pos i)) (by rw [← hs,h];simp)
  refine ⟨b,s,hn,?_⟩
  intro i j
  have hmap : f (B (b i) (b j)) =
      (f ∘ T (b i)) ⬝ᵥ (G.map f) *ᵥ (f ∘ T (b j)) := by
    rw [hb,RingHom.map_dotProduct]
    exact congrArg (dotProduct _) (funext (f.map_mulVec G _))
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← hmap]
  split
  next h =>
    subst j
    rw [← mul_assoc,← sq,hs,inv_mul_cancel₀ (pos i)]
  next h =>
    have h0 : B (b i) (b j) = 0 := by
      simp only [b,Basis.reindex_apply]
      exact hv (e.symm.injective.ne h)
    rw [h0,map_zero,mul_zero,mul_zero]

end RDS.Chord



