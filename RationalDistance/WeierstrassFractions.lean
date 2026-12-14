import RationalDistance.CurveZeros
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Put rational functions on a line or a short Weierstrass curve over
a common denominator in the abscissa. No parameterizing functions are
assumed as part of the classification theorem. -/
noncomputable section
namespace RDS
open Polynomial Finset
variable {K E : Type} [Field K] [Field E] [Algebra K E] {d : ℕ}

/-- The usual two alternatives of the genus-zero/genus-one classification.
In the first case y is zero. -/
structure StandardGenerators (K E : Type) [Field K] [Field E] [Algebra K E] where
  cubic : Bool
  a : K
  b : K
  smooth : cubic = true → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0
  x : E
  y : E
  transcendental : Transcendental K x
  relation : if cubic then y^2 = x^3 + algebraMap K E a * x + algebraMap K E b else y = 0
  generate : IntermediateField.adjoin K ({x,y} : Set E) = ⊤

namespace StandardGenerators
variable (G : StandardGenerators K E)

def rhs : K[X] := if G.cubic then X^3 + C G.a * X + C G.b else 0

theorem rhs_eval : aeval G.x G.rhs = G.y^2 := by
  have h := G.relation
  cases hc : G.cubic <;> simp [hc] at h
  · simp [rhs,hc,h]
  simp [rhs,hc,h]

theorem norm (a b : K[X]) (h : aeval G.x a + G.y * aeval G.x b ≠ 0) :
    aeval G.x (a^2 - G.rhs * b^2) ≠ 0 := by
  have inj := transcendental_iff_injective.mp G.transcendental
  apply (map_ne_zero_iff _ inj).mpr
  cases hc : G.cubic
  · have hy : G.y = 0 := by simpa [hc] using G.relation
    have ha : a ≠ 0 := by intro ha; simp [ha,hy] at h
    simpa [rhs,hc] using pow_ne_zero 2 ha
  let D : Chart K 0 := ⟨true,G.a,G.b,1,fun _ => 0,fun _ => 0⟩
  have hn : a ≠ 0 ∨ b ≠ 0 := by by_contra! he; simp [he.1,he.2] at h
  simpa only [rhs,hc,if_true,Chart.rhs,D] using D.norm_nonzero a b hn

def Fraction (z : E) := ∃ a b q : K[X], aeval G.x q ≠ 0 ∧
  z * aeval G.x q = aeval G.x a + G.y * aeval G.x b

theorem fraction (z : E) : G.Fraction z := by
  have hz : z ∈ IntermediateField.adjoin K ({G.x,G.y} : Set E) := by rw [G.generate];trivial
  induction hz using IntermediateField.adjoin_induction with
  | mem x h =>
    rcases h with rfl|h
    · exact ⟨X,0,1,by simp,by simp⟩
    rw [Set.mem_singleton_iff] at h
    subst x
    exact ⟨0,1,1,by simp,by simp⟩
  | algebraMap c => exact ⟨C c,0,1,by simp,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,q,hq,e⟩ := hx
    obtain ⟨u,v,s,hs,f⟩ := hy
    refine ⟨a*s+u*q,b*s+v*q,q*s,by rw [map_mul];exact mul_ne_zero hq hs,?_⟩
    simp only [map_add,map_mul]
    linear_combination (aeval G.x s) * e + (aeval G.x q) * f
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,q,hq,e⟩ := hx
    obtain ⟨u,v,s,hs,f⟩ := hy
    refine ⟨a*u+G.rhs*b*v,b*u+a*v,q*s,by rw [map_mul];exact mul_ne_zero hq hs,?_⟩
    simp only [map_add,map_mul,G.rhs_eval]
    rw [mul_mul_mul_comm x y,e,f]
    ring
  | inv x _ hx =>
    by_cases hn : x = 0
    · exact ⟨0,0,1,by simp,by simp [hn]⟩
    obtain ⟨a,b,q,hq,e⟩ := hx
    have h := G.norm a b (by rw [← e]; exact mul_ne_zero hn hq)
    refine ⟨q*a,-(q*b),a^2-G.rhs*b^2,h,?_⟩
    apply mul_left_cancel₀ hn
    rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul]
    simp only [map_sub,map_pow,map_mul,map_neg,G.rhs_eval]
    linear_combination -(aeval G.x a - G.y * aeval G.x b) * e

theorem common (z : Fin d → E) : ∃ (q : K[X]) (a b : Fin d → K[X]),
    aeval G.x q ≠ 0 ∧ ∀ i, z i * aeval G.x q =
      aeval G.x (a i) + G.y * aeval G.x (b i) := by
  choose a b q hq h using fun i => G.fraction (z i)
  let t i := ∏ j ∈ univ.erase i, q j
  refine ⟨∏ i, q i,fun i => a i * t i,fun i => b i * t i,?_,?_⟩
  · rw [map_prod]
    exact prod_ne_zero_iff.mpr fun i _ => hq i
  intro i
  rw [← mul_prod_erase _ q (mem_univ i),map_mul,← mul_assoc,h,map_mul,map_mul]
  unfold t
  ring

end StandardGenerators
end RDS
