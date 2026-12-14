import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Rational distances and curves in arbitrary dimension, §1.
Use the Euclidean norm in the real ambient space, and the Gram matrix in coordinates. -/

noncomputable section
open Matrix
namespace RDS

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Vec (K : Type) (d : ℕ) := Fin d → K
abbrev Gram (K : Type) (d : ℕ) := Matrix (Fin d) (Fin d) K

def RationalDistances {E : Type} [MetricSpace E] (S : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∃ r : ℚ, dist x y = (r : ℝ)

variable {K : Type} {d : ℕ}

def quad [Field K] (G : Gram K d) (v : Vec K d) : K :=
  v ⬝ᵥ G *ᵥ v

def Positive [Field K] [LinearOrder K] (G : Gram K d) : Prop :=
  (∀ i j, G i j = G j i) ∧ ∀ v, v ≠ 0 → 0 < quad G v

def Compatible [Field K] (G : Gram K d) (S : Set (Vec K d)) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∃ z : K, quad G (x - y) = z ^ 2

/-- The affine line through `o` in direction `v`, parametrized over `K`. -/
def affineLine [Field K] (o v : Vec K d) : Set (Vec K d) :=
  {x | ∃ t : K, x = o + t • v}

lemma quad_smul [Field K] (G : Gram K d) (a : K) (v : Vec K d) :
    quad G (a • v) = a ^ 2 * quad G v := by
  simp only [quad, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- If a compatible set contains two distinct points on an affine line, then
the quadratic form takes a square value on the line's direction. -/
theorem direction_is_square_of_two_points_on_line [Field K]
    (G : Gram K d) (S : Set (Vec K d)) (o v : Vec K d)
    (hS : Compatible G S) (hline : S ⊆ affineLine o v)
    {x y : Vec K d} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    ∃ r : K, quad G v = r ^ 2 := by
  obtain ⟨a, rfl⟩ := hline hx
  obtain ⟨b, rfl⟩ := hline hy
  have hv : v ≠ 0 := by
    intro hv
    apply hxy
    simp [hv]
  have hab : a - b ≠ 0 := by
    intro hab
    apply hxy
    simp [sub_eq_zero.mp hab]
  obtain ⟨z, hz⟩ := hS hx hy
  have hscale : (a - b) ^ 2 * quad G v = z ^ 2 := by
    rw [add_sub_add_left_eq_sub, ← sub_smul, quad_smul] at hz
    exact hz
  refine ⟨z / (a - b), ?_⟩
  calc
    quad G v = ((a - b) ^ 2 * quad G v) / (a - b) ^ 2 := by
      field_simp
    _ = z ^ 2 / (a - b) ^ 2 := by rw [hscale]
    _ = (z / (a - b)) ^ 2 := by field_simp [hab]

/-- A square value on the direction makes the full affine line compatible. -/
theorem compatible_affineLine [Field K] (G : Gram K d) (o v : Vec K d)
    {r : K} (hr : quad G v = r ^ 2) : Compatible G (affineLine o v) := by
  intro x hx y hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  refine ⟨(a - b) * r, ?_⟩
  rw [add_sub_add_left_eq_sub, ← sub_smul, quad_smul, hr]
  ring

/-- A nonzero direction parametrizes an infinite affine line over an infinite field. -/
theorem affineLine_infinite [Field K] [Infinite K] (o v : Vec K d)
    (hv : v ≠ 0) : (affineLine o v).Infinite := by
  let p : K → Vec K d := fun t => o + t • v
  have hp : Function.Injective p := by
    intro a b hab
    have hv' : ∃ i, v i ≠ 0 := by
      by_contra h
      push_neg at h
      apply hv
      funext i
      exact h i
    obtain ⟨i, hi⟩ := hv'
    have hsub : a • v = b • v := add_left_cancel hab
    have hcoord := congrFun hsub i
    simp only [Pi.smul_apply, smul_eq_mul] at hcoord
    exact (mul_right_cancel₀ hi hcoord)
  have hrange : (Set.range p).Infinite := Set.infinite_range_of_injective hp
  exact hrange.mono (by
    rintro x ⟨t, rfl⟩
    exact ⟨t, rfl⟩)

/-- Any compatible set on an affine line with at least two distinct points
extends to the whole line. Over an infinite field the extension is infinite. -/
theorem infinite_extension_of_affineLine [Field K] [Infinite K]
    (G : Gram K d) (S : Set (Vec K d)) (o v : Vec K d)
    (hS : Compatible G S) (hline : S ⊆ affineLine o v)
    (htwo : ∃ x ∈ S, ∃ y ∈ S, x ≠ y) :
    ∃ T : Set (Vec K d), S ⊆ T ∧ T.Infinite ∧ Compatible G T ∧
      T = affineLine o v := by
  obtain ⟨x, hx, y, hy, hxy⟩ := htwo
  obtain ⟨a, rfl⟩ := hline hx
  obtain ⟨b, rfl⟩ := hline hy
  have hv : v ≠ 0 := by
    intro hv
    apply hxy
    simp [hv]
  obtain ⟨r, hr⟩ := direction_is_square_of_two_points_on_line
    G S o v hS hline hx hy hxy
  refine ⟨affineLine o v, hline, affineLine_infinite o v hv,
    compatible_affineLine G o v hr, rfl⟩

lemma Compatible.mono [Field K] {G : Gram K d} {S T : Set (Vec K d)}
    (h : Compatible G T) (hs : S ⊆ T) : Compatible G S :=
  fun _ hx _ hy => h (hs hx) (hs hy)

lemma quad_neg [Field K] (G : Gram K d) (x : Vec K d) : quad G (-x) = quad G x := by
  simp [quad, mulVec_neg]

lemma quad_swap [Field K] (G : Gram K d) (x y : Vec K d) :
    quad G (x - y) = quad G (y - x) := by
  rw [← quad_neg, neg_sub]

lemma rat_of_sq {a : ℝ} (ha : 0 ≤ a) {z : ℚ} (h : a ^ 2 = (z : ℝ) ^ 2) :
    ∃ r : ℚ, a = (r : ℝ) := by
  refine ⟨|z|, ?_⟩
  rw [Rat.cast_abs, ← abs_of_nonneg ha, (sq_eq_sq_iff_abs_eq_abs _ _).mp h]

end RDS
