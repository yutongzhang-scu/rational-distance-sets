import RationalDistance.SignLift
import RationalDistance.PointStalk
import Mathlib.RingTheory.Localization.Submodule
import RationalDistance.Cotangent
import RationalDistance.Shrink
import RationalDistance.DimensionDrop

/-! Extension of coordinate automorphisms to smooth models.
The classification and normality inputs are separated from the group bounds. -/
noncomputable section
namespace RDS
open Set
variable {K : Type} [Field K] {d r : ℕ} {g : Genus K}

def FieldSigns (S : Set (Vec K d)) (hs : CurveSet S) (r : ℕ) : Prop :=
  letI := hs.2.1.isPrime
  Nonempty (AlgebraSigns K (FractionRing (Poly K d ⧸ equations S)) r)

theorem field_signs {S : Set (Vec K d)} (hs : CurveSet S) (h : SignFamily S r) :
    FieldSigns S hs r := by
  letI := hs.2.1.isPrime
  obtain ⟨T⟩ := coordinate_signs h
  exact T.extend (F := FractionRing (Poly K d ⧸ equations S))

/-- An equivariant lift on a dense open. Identity on an open determines
the rational self-map of the entire smooth projective model. -/
structure CurveModels (g : Genus K) : Prop where
  classify : ∀ d (S : Set (Vec K d)), CurveSet S → g d (equations S) ≤ 1 →
    ∃ C : Chart K d, C.smooth ∧ C.points ⊆ zar S ∧ (S \ C.points).Finite ∧
      ∃ Q : Poly K d, (∃ x ∈ C.points, MvPolynomial.eval x Q ≠ 0) ∧
        ∀ x ∈ C.points, MvPolynomial.eval x Q ≠ 0 →
        SmoothStalk (Localization (denominators C.points x))
  conic : ∀ d (S : Set (Vec K d)), ∀ hs : CurveSet S, g d (equations S) = 0 →
    ∀ r, FieldSigns S hs r → Nonempty (ConicAction r)
  genusOne : ∀ d (S : Set (Vec K d)), ∀ hs : CurveSet S, g d (equations S) = 1 →
    ∀ r, FieldSigns S hs r → Nonempty (EllipticAction r)

theorem remove_finite {S : Set (Vec K d)} (hs : S.Infinite) (hp : PrimeEquations S)
    {T : Set (Vec K d)} (ht : (S \ T).Finite) (hsub : T ⊆ zar S) :
    zar T = zar S := by
  classical
  apply Subset.antisymm ((zar_mono hsub).trans (zar_idem _).subset)
  intro x hx P hP
  apply hx
  have hh : ∃ Q, ¬ Vanishes S Q ∧ Vanishes (S \ T) Q := by
    have aux : ∀ E : Set (Vec K d), E.Finite → ∃ Q, ¬ Vanishes S Q ∧ Vanishes E Q := by
      intro E hE
      induction E, hE using Set.Finite.induction_on with
      | empty => exact ⟨1,hp.1,by simp [Vanishes]⟩
      | @insert a E _ _ ih =>
        obtain ⟨Q,hq,hE⟩ := ih
        obtain ⟨i,hi⟩ : ∃ i, ¬ Vanishes S (MvPolynomial.X i - MvPolynomial.C (a i)) := by
          by_contra! hall
          apply hs
          apply (finite_singleton a).subset
          intro y hy
          change y = a
          funext j
          simpa [sub_eq_zero] using (hall j y hy)
        refine ⟨(MvPolynomial.X i - MvPolynomial.C (a i)) * Q,
          fun hz => (hp.2 _ _ hz).elim hi hq,?_⟩
        rintro y (rfl | hy)
        · simp
        rw [map_mul,hE y hy,mul_zero]
    exact aux _ ht
  obtain ⟨Q,hq,hE⟩ := hh
  apply (hp.2 P Q _).resolve_right hq
  intro y hy
  rw [map_mul]
  by_cases h : y ∈ T
  · rw [hP y h,zero_mul]
  rw [hE y ⟨hy,h⟩,mul_zero]

theorem CurveModels.theory (M : CurveModels g) : CurveTheory g where
  classify := by
    intro n S hs hg
    obtain ⟨C,hm,hsub,hfin,Q,hQ,hn⟩ := M.classify _ S hs hg
    have hi : C.points.Infinite := by
      intro hf
      apply hs.1
      apply (hfin.union hf).subset
      intro x hx
      by_cases h : x ∈ C.points
      · exact Or.inr h
      exact Or.inl ⟨hx,h⟩
    have hd : C.domain.Infinite := fun hf => hi (hf.image _)
    have hv : C.varying := by
      obtain ⟨p,hp⟩ := hd.nonempty
      by_contra h
      apply hi
      apply (finite_singleton (C.value p)).subset
      rintro _ ⟨q,hq,rfl⟩
      exact (of_not_not fun he => h ⟨p,hp,q,hq,he⟩ : C.value p = C.value q).symm
    obtain ⟨U,hu,hsu,hl⟩ := C.shrink hv hm (C.finite_section Q hQ)
    have hf : (S \ U.points).Finite := by
      apply (hfin.union hl).subset
      intro x hx
      by_cases h : x ∈ C.points
      · exact Or.inr ⟨h,hx.2⟩
      exact Or.inl ⟨hx.1,h⟩
    have hiu : U.points.Infinite := fun h => hi ((hl.union h).subset (by
      intro x hx
      by_cases h' : x ∈ U.points
      · exact Or.inr h'
      exact Or.inl ⟨hx,h'⟩))
    have he := remove_finite hs.1 hs.2.1 hf (fun _ hx => hsub (hsu hx).1)
    have heq : equations U.points = equations C.points := by
      have hz := he.trans (remove_finite hs.1 hs.2.1 hfin hsub).symm
      ext p
      change Vanishes U.points p ↔ Vanishes C.points p
      rw [← vanishes_zar, hz,vanishes_zar]
    have hn' : ValuationStalks U.points := by
      intro x hx
      have ht := hn x (hsu hx).1 (fun h => (hsu hx).2 ⟨(hsu hx).1,h⟩)
      unfold denominators at ht ⊢
      rw [heq]
      let M := idealDenominators (equations C.points) x
      letI : IsNoetherianRing (Localization M) :=
        IsLocalization.isNoetherianRing M _ (by infer_instance)
      have hprime : PrimeEquations C.points := by
        simpa only [PrimeEquations,vanishes_zar] using C.prime_zar hi
      obtain ⟨hl,hd'⟩ := point_stalk hprime (hsu hx).1
      letI : IsLocalRing (Localization M) := hl
      letI : IsDomain (Localization M) := hd'
      exact SmoothStalk.comparable (R := Localization M) ht
    have hp : PrimeEquations U.points := by
      simpa only [PrimeEquations,vanishes_zar] using U.prime_zar hiu
    exact ⟨U,U.good_of_infinite hu hiu,he,hf,hn'.division.square hp⟩
  rational := by
    intro n S hs hg r h
    obtain ⟨C⟩ := M.conic _ S hs hg r (field_signs hs h)
    exact C.bound
  elliptic := by
    intro n S hs hg r h
    obtain ⟨C⟩ := M.genusOne _ S hs hg r (field_signs hs h)
    exact C.bound

end RDS


