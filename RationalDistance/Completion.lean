import RationalDistance.CurveInputs

/-! §4 via a maximal compatible set and elementary abelian groups. -/
noncomputable section
open Set MvPolynomial
namespace RDS
variable {K : Type} [Field K] {d n : ℕ}

def Chart.select (C : Chart K n) (f : Fin d → Fin n) : Chart K d :=
  ⟨C.cubic,C.a,C.b,C.den,C.left ∘ f,C.right ∘ f⟩

lemma Chart.select_points (C : Chart K n) (f : Fin d → Fin n) :
    (C.select f).points = project f '' C.points := by
  rw [Chart.points,Chart.points,image_image]
  rfl

lemma zar_mono {S T : Set (Vec K d)} (h : S ⊆ T) : zar S ⊆ zar T :=
  fun _ hx p hp => hx p fun y hy => hp y (h hy)

lemma project_zar (f : Fin d → Fin n) (S : Set (Vec K n)) :
    project f '' zar S ⊆ zar (project f '' S) := by
  rintro _ ⟨z,hz,rfl⟩ P hp
  have he := hz (rename f P) (by
    intro y hy
    rw [eval_rename]
    exact hp _ (mem_image_of_mem _ hy))
  rw [eval_rename] at he
  exact he

theorem finite_dimension {S : Set (Vec K d)} (hs : S.Finite) :
    AlgebraicDimensionLEOne S := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact fun _ _ => ⟨1,one_ne_zero,by simp⟩
  | @insert a s _ _ ih =>
    exact (AlgebraicDimensionLEOne.singleton a).union ih

variable [CharZero K] {g : Genus K} (ct : CurveTheory g) (hf : CurveFiniteness g)
include ct hf

/-- Pass every square test satisfied on the original piece. -/
theorem enlarge_piece {S : Set (Vec K d)} (h : CurveSet S)
    (F : Set (Poly K d)) (hs : ∀ p ∈ F, SplitOn S p) :
    ∃ C : Chart K d, C.good ∧ (S \ C.points).Finite ∧
      C.points ⊆ zar S ∧ ∀ P ∈ F, SplitOn C.points P := by
  obtain ⟨n,r,t,ht⟩ := simultaneous_squares (ct.signBound hf) h F hs
  obtain ⟨A,ha,haz,hfin,hsq⟩ := curve_chart ct hf t.curve
  have hi : (S \ (A.select t.idx).points).Finite := by
    rw [Chart.select_points]
    apply (hfin.image (project t.idx)).subset
    intro x hx
    obtain ⟨z,hz,rfl⟩ := t.onto.symm.subset hx.1
    exact ⟨z,⟨hz,fun he => hx.2 (mem_image_of_mem _ he)⟩,rfl⟩
  have hg : (A.select t.idx).good := by
    refine Chart.good_of_infinite _ ha.1 ?_
    exact (h.1.diff hi).mono fun x hx => by
      by_contra hn
      exact hx.2 ⟨hx.1,hn⟩
  refine ⟨_,hg,hi,?_,?_⟩
  · rw [Chart.select_points]
    exact (image_mono haz).trans ((project_zar _ _).trans (zar_mono t.onto.subset))
  intro P hp
  rw [Chart.select_points]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨s,he⟩ := hsq _ (ht P hp) z hz
  exact ⟨s,(t.eval_pull P z).symm.trans he⟩

/-- Every subset of M can be covered inside M by charts and finitely
many points. The subset itself need not have such a presentation. -/
theorem maximal_presented {G : Gram K d} {M : Set (Vec K d)}
    (hc : Compatible G M) (hd : AlgebraicDimensionLEOne M)
    (hmax : ∀ x ∈ zar M, (∀ y ∈ M, ∃ z, quad G (x-y) = z^2) → x ∈ M) :
    Presented M := by
  let P := fun S : Set (Vec K d) => S ⊆ M → ∃ T, S ⊆ T ∧ T ⊆ M ∧ Presented T
  have aux (S : Set (Vec K d)) : P S := by
    apply prime_induction P
    · exact fun T h hsub => ⟨T,Subset.rfl,hsub,Presented.finite h⟩
    · intro T hi hp hsub
      let F := distPoly G '' M
      have hh : ∀ p ∈ F, SplitOn T p := by
        rintro _ ⟨y,hy,rfl⟩ x hx
        rw [eval_distPoly]
        exact hc (hsub hx) hy
      obtain ⟨C,hg,hfin,hz,hc'⟩ := enlarge_piece ct hf ⟨hi,hp,hd.mono hsub⟩ F hh
      have hass : C.points ⊆ M := by
        intro x hx
        apply hmax x (zar_mono hsub (hz hx))
        intro y hy
        simpa only [eval_distPoly] using hc' _ (mem_image_of_mem (distPoly G) hy) x hx
      refine ⟨(T \ C.points) ∪ C.points,?_,union_subset
        (diff_subset.trans hsub) hass,T \ C.points,{C},hfin,finite_singleton C,?_,?_⟩
      · intro x hx
        by_cases he : x ∈ C.points
        · exact Or.inr he
        exact Or.inl ⟨hx,he⟩
      · simpa using hg
      simp
    intro A B ha hb hs
    obtain ⟨T,hT,hT',ht⟩ := ha (subset_union_left.trans hs)
    obtain ⟨U,hU,hU',hu⟩ := hb (subset_union_right.trans hs)
    exact ⟨T ∪ U,union_subset_union hT hU,union_subset hT' hU',ht.union hu⟩
  obtain ⟨T,hm,ht,hT⟩ := aux M Subset.rfl
  exact Set.Subset.antisymm ht hm ▸ hT

/-- Proposition 4.2. This proof works without positive definiteness. -/
theorem proposition_4_2 {G : Gram K d} {S : Set (Vec K d)}
    (hc : Compatible G S) (hd : AlgebraicDimensionLEOne S) : Completion G S := by
  obtain ⟨M,hm,hz,hcM,hmax⟩ := maximal_inside hc (subset_zar S)
  have he : zar M ⊆ zar S := by simpa only [zar_idem] using zar_mono hz
  have hp := maximal_presented ct hf hcM ((dimension_zar hd).mono hz)
    (fun x hx => hmax x (he hx))
  exact hp.completion hm hcM

end RDS
