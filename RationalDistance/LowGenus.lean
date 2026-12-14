import RationalDistance.FromGenerators
import RationalDistance.ResolvedPairing
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! A dimension-one affine curve with a smooth rational point has a
smooth projective model with a rational point. Only function-field
classification and standard geometric automorphism facts are used. -/
noncomputable section
namespace RDS
open Chord Canonical Set MvPolynomial
variable {K : Type} [Field K] {d : ℕ} {S : Set (Vec K d)}

theorem CurveSet.trdeg (hs : CurveSet S) : Algebra.trdeg K (CoordRing S) = 1 := by
  apply le_antisymm ((dimension_iff_trdeg _).mp hs.2.2)
  rw [Cardinal.one_le_iff_ne_zero]
  intro h
  haveI := hs.2.1.isPrime
  haveI : Algebra.IsAlgebraic K (CoordRing S) := trdeg_eq_zero_iff.mp h
  have hf (i : Fin d) : ((fun x : Vec K d => x i) '' S).Finite := by
    obtain ⟨P,hp,he⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) (res S (X i))
    apply (Polynomial.finite_setOf_isRoot hp).subset
    rintro _ ⟨x,hx,rfl⟩
    let f := Ideal.Quotient.liftₐ (equations S) (aeval x) (fun q hq => hq x hx)
    have hfx : f (res S (X i)) = x i := eval_X _
    have H := Polynomial.aeval_algHom_apply f (res S (X i)) P
    rw [hfx,he,map_zero] at H
    exact H
  exact hs.1 ((Set.Finite.pi' hf).subset (fun x hx i => ⟨x,hx,rfl⟩))

/-- Tangent and cotangent dimensions agree at a rational point. -/
def TangentCotangent (K : Type) [Field K] : Prop :=
  ∀ (d : ℕ) (I : Ideal (Poly K d)), I.IsPrime →
    ∀ p, SmoothAt I p 1 → SmoothStalk (Localization (idealDenominators I p))

/-- Standard low-genus theorems for one-variable regular function fields
with a rational place. The place is specified by a smooth affine point.
No choice of parameterization of a given point set is part of the data. -/
structure LowGenus (K : Type) [Field K] : Prop where
  classification : ∀ (d : ℕ) (I : Ideal (Poly K d)) (_hi : I.IsPrime),
    GeomPrime I → Algebra.trdeg K (Poly K d ⧸ I) = 1 →
      ∀ p, SmoothAt I p 1 →
        let E := FractionRing (Poly K d ⧸ I)
        (genusClass K E ≤ 1 → Nonempty (StandardGenerators K E)) ∧
        (genusClass K E = 0 → Nonempty (RationalAut K E)) ∧
        (genusClass K E = 1 → Nonempty (GenusOneAut K E))

theorem LowGenus.at_curve (C : LowGenus K) (sm : GenericSmooth K) (hs : CurveSet S) :
    letI := hs.2.1.isPrime
    let E := FractionRing (CoordRing S)
    (genus K d (equations S) ≤ 1 → Nonempty (StandardGenerators K E)) ∧
    (genus K d (equations S) = 0 → Nonempty (RationalAut K E)) ∧
    (genus K d (equations S) = 1 → Nonempty (GenusOneAut K E)) := by
  obtain ⟨p,_,⟨T⟩⟩ := smooth_point (k := 1) sm hs.2.1 (by simpa using hs.trdeg)
  unfold genus
  rw [dif_pos hs.2.1.isPrime]
  exact C.classification d _ hs.2.1.isPrime hs.2.1.geometric hs.trdeg p T

theorem LowGenus.curves (C : LowGenus K) (sm : GenericSmooth K)
    (tc : TangentCotangent K) : CurveModels (genus K) where
  classify := by
    intro n S hs hg
    obtain ⟨G⟩ := (C.at_curve sm hs).1 hg
    obtain ⟨T,ht,hsub,hf⟩ := hs.chart_from_generators G
    obtain ⟨Q,hQ,hsmooth⟩ := sm n _ hs.2.1.isPrime 1 (by simpa using hs.trdeg)
    have heq : equations T.points = equations S := by
      ext u
      change Vanishes T.points u ↔ Vanishes S u
      rw [← vanishes_zar,remove_finite hs.1 hs.2.1 hf hsub,vanishes_zar]
    refine ⟨T,ht,hsub,hf,Q,?_,?_⟩
    · by_contra! hn
      exact hQ (heq ▸ (show Q ∈ equations T.points from hn))
    intro p hp hn
    obtain ⟨H⟩ := hsmooth p (fun u hu => hsub hp u hu) hn
    unfold denominators
    rw [heq]
    exact tc n _ hs.2.1.isPrime p H
  conic := by
    intro n S hs hg r h
    letI := hs.2.1.isPrime
    obtain ⟨A⟩ := (C.at_curve sm hs).2.1 hg
    obtain ⟨s⟩ := h
    exact ⟨A.conic s⟩
  genusOne := by
    intro n S hs hg r h
    letI := hs.2.1.isPrime
    obtain ⟨A⟩ := (C.at_curve sm hs).2.2 hg
    obtain ⟨s⟩ := h
    exact A.elliptic s

theorem LowGenus.complete [CharZero K] (C : LowGenus K) (sm : GenericSmooth K)
    (tc : TangentCotangent K) (bl : AffineBL (gt K))
    {G : Gram K d} (hc : Compatible G S) (hd : AlgebraicDimensionLEOne S) : Completion G S :=
  proposition_4_2 (C.curves sm tc).theory (bl.finiteness (genus_criterion K)) hc hd

end RDS
