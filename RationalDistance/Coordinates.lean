import RationalDistance.Basic

/-! §1. Construction of rational coordinates, including the zero dimensional case. -/
noncomputable section
open Matrix Set
open scoped RealInnerProductSpace
namespace RDS

variable {n d : ℕ} {S : Set (Space n)}

lemma polarization (h : RationalDistances S) {p x y : Space n}
    (hp : p ∈ S) (hx : x ∈ S) (hy : y ∈ S) :
    ∃ a : ℚ, (a : ℝ) = ⟪x - p, y - p⟫ := by
  obtain ⟨a, ha⟩ := h hx hp
  obtain ⟨b, hb⟩ := h hy hp
  obtain ⟨c, hc⟩ := h hx hy
  refine ⟨(a^2 + b^2 - c^2) / 2, ?_⟩
  rw [dist_eq_norm] at ha hb hc
  have hh := norm_sub_sq_real (x - p) (y - p)
  rw [sub_sub_sub_cancel_right, ha, hb, hc] at hh
  push_cast
  linarith

/-- An affine chart with a basis chosen from the translated set. -/
structure Frame (n d : ℕ) where
  origin : Space n
  v : Fin d → Space n
  li : LinearIndependent ℝ v
  G : Gram ℚ d
  gram_eq : ∀ i j, (G i j : ℝ) = ⟪v i, v j⟫

namespace Frame
variable (A : Frame n d)

def point (x : Vec ℚ d) : Space n :=
  (∑ i, (x i : ℝ) • A.v i) + A.origin

lemma map_gram : A.G.map (Rat.castHom ℝ) = gram ℝ A.v :=
  Matrix.ext fun i j => A.gram_eq i j

lemma gram_unit : IsUnit A.G := by
  have hr := (posDef_gram_of_linearIndependent A.li).isUnit
  rw [isUnit_iff_isUnit_det, ← A.map_gram] at hr
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h
  apply hr.ne_zero
  change (A.G.map fun a => (a : ℝ)).det = 0
  rw [← Rat.cast_det, h, Rat.cast_zero]

lemma sum_sq (x : Vec ℚ d) :
    ((quad A.G x : ℚ) : ℝ) = ‖∑ i, (x i : ℝ) • A.v i‖ ^ 2 := by
  let c : Vec ℝ d := fun i => (x i : ℝ)
  have h := star_dotProduct_gram_mulVec A.v c c
  rw [real_inner_self_eq_norm_sq, ← A.map_gram] at h
  simpa [quad, dotProduct, mulVec, c] using h

lemma dist_sq (x y : Vec ℚ d) :
    dist (A.point x) (A.point y) ^ 2 = ((quad A.G (x - y) : ℚ) : ℝ) := by
  rw [A.sum_sq, dist_eq_norm, point, point, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  simp [sub_smul]

lemma injective : Function.Injective A.point := by
  intro x y he
  have hz : ∑ i, ((x - y) i : ℝ) • A.v i = 0 := by
    simpa [point, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using he
  have hz' := Fintype.linearIndependent_iff.mp A.li (fun i => ((x - y) i : ℝ)) hz
  ext i
  simpa [sub_eq_zero] using hz' i

lemma positive : Positive A.G := by
  constructor
  · intro i j
    apply Rat.cast_injective (α := ℝ)
    rw [A.gram_eq, A.gram_eq, real_inner_comm]
  intro x hx
  have h : 0 < dist (A.point x) (A.point 0) ^ 2 := sq_pos_of_pos
    (dist_pos.mpr (A.injective.ne hx))
  rw [A.dist_sq, sub_zero] at h
  exact_mod_cast h

lemma rational_coords {y : Space n} (hy : y ∈ Submodule.span ℝ (range A.v))
    (hr : ∀ i, ∃ a : ℚ, (a : ℝ) = ⟪A.v i, y⟫) :
    ∃ x, A.point x = y + A.origin := by
  choose r h using hr
  obtain ⟨x,hx⟩ := (mulVec_surjective_iff_isUnit.mpr A.gram_unit) r
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
  have hu := (posDef_gram_of_linearIndependent A.li).isUnit
  have he : (Rat.castHom ℝ) ∘ x = c := by
    apply mulVec_injective_iff_isUnit.mpr hu
    funext i
    calc
      _ = (r i : ℝ) := by
        rw [← hx, ← A.map_gram]
        exact ((Rat.castHom ℝ).map_mulVec A.G x i).symm
      _ = _ := by
        rw [h, ← hc, inner_sum]
        simp [mulVec, dotProduct, real_inner_smul_right, mul_comm]
  refine ⟨x, ?_⟩
  unfold point
  change (∑ i, ((Rat.castHom ℝ) ∘ x) i • A.v i) + _ = _
  rw [he, hc]

lemma lift_compatible (T : Set (Vec ℚ d)) :
    RationalDistances (A.point '' T) ↔ Compatible A.G T := by
  constructor
  · intro h x hx y hy
    obtain ⟨r,hr⟩ := h (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    refine ⟨r, Rat.cast_injective (α := ℝ) ?_⟩
    rw [← A.dist_sq, hr, Rat.cast_pow]
  · rintro h _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz⟩ := h hx hy
    apply rat_of_sq dist_nonneg (z := z)
    rw [A.dist_sq, hz, Rat.cast_pow]

def Adapted (S : Set (Space n)) : Prop :=
  A.origin ∈ S ∧ (∀ i, A.v i + A.origin ∈ S) ∧ S ⊆ range A.point

lemma in_span (h : A.Adapted S) (x : Vec ℚ d) : A.point x ∈ affineSpan ℝ S := by
  have hp := mem_affineSpan ℝ h.1
  apply AffineSubspace.vadd_mem_of_mem_direction _ hp
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  have hdir := AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ (h.2.1 i)) hp
  simpa using hdir

lemma span_eq (h : A.Adapted S) {T : Set (Vec ℚ d)} (hs : S ⊆ A.point '' T) :
    affineSpan ℝ (A.point '' T) = affineSpan ℝ S := by
  refine le_antisymm (affineSpan_le.mpr ?_) (affineSpan_mono ℝ hs)
  rintro _ ⟨x, -, rfl⟩
  exact A.in_span h x

end Frame

theorem coordinates (h : RationalDistances S) (hs : S.Nonempty) :
    ∃ d ≤ n, ∃ A : Frame n d, A.Adapted S ∧
      Compatible A.G (A.point ⁻¹' S) ∧ A.point '' (A.point ⁻¹' S) = S := by
  classical
  obtain ⟨p,hp⟩ := hs
  let W := (fun x => x - p) '' S
  obtain ⟨b,hb,he,hli⟩ := exists_linearIndependent ℝ W
  letI : Finite b := hli.finite
  letI : Fintype b := Fintype.ofFinite b
  let d := Fintype.card b
  let e : Fin d ≃ b := (Fintype.equivFin b).symm
  let v : Fin d → Space n := fun i => (e i : Space n)
  have hli' : LinearIndependent ℝ v := hli.comp e e.injective
  have hmem (i) : v i ∈ W := hb (e i).property
  have hv (i) : v i + p ∈ S := by
    obtain ⟨x,hx,hxp⟩ := hmem i
    rw [← hxp, sub_add_cancel]
    exact hx
  have hr (i j) : ∃ r : ℚ, (r : ℝ) = ⟪v i, v j⟫ := by
    simpa using polarization h hp (hv i) (hv j)
  choose G hG using hr
  let A : Frame n d := ⟨p,v,hli',Matrix.of G,hG⟩
  have hspan : range A.v = b := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · intro hx
      exact ⟨e.symm ⟨x,hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩
  have hsub : S ⊆ range A.point := by
    intro x hx
    have hm : x - p ∈ Submodule.span ℝ (range A.v) := by
      rw [hspan, he]
      exact Submodule.subset_span ⟨x,hx,rfl⟩
    have hr' (i) : ∃ a : ℚ, (a : ℝ) = ⟪A.v i, x - p⟫ := by
      simpa [A] using polarization h hp (hv i) hx
    obtain ⟨c,hc⟩ := A.rational_coords hm hr'
    exact ⟨c,hc.trans (sub_add_cancel x p)⟩
  have hi := image_preimage_eq_of_subset hsub
  refine ⟨d, ?_, A, ⟨hp,hv,hsub⟩, (A.lift_compatible _).mp ?_, hi⟩
  · simpa [Space] using hli'.fintype_card_le_finrank
  · rwa [hi]

end RDS
