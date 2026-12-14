import RationalDistance.Lifts
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Dimension via the actual affine coordinate ring. -/
noncomputable section
open Set MvPolynomial Algebra Cardinal
namespace RDS
variable {K : Type} [Field K] {d : ℕ}

abbrev CoordRing (S : Set (Vec K d)) := Poly K d ⧸ equations S
abbrev res (S : Set (Vec K d)) := Ideal.Quotient.mkₐ K (equations S)

lemma res_zero {S : Set (Vec K d)} {p : Poly K d} :
    res S p = 0 ↔ Vanishes S p := Ideal.Quotient.eq_zero_iff_mem

lemma res_eq {S : Set (Vec K d)} {p q : Poly K d} :
    res S p = res S q ↔ ∀ x ∈ S, eval x p = eval x q := by
  rw [← sub_eq_zero,← map_sub,res_zero]
  simp [Vanishes,sub_eq_zero]

lemma PrimeEquations.isPrime {S : Set (Vec K d)} (hp : PrimeEquations S) :
    (equations S).IsPrime :=
  ⟨(Ideal.ne_top_iff_one _).mpr hp.1,fun {p q} => hp.2 p q⟩

lemma pair_vanish (S : Set (Vec K d)) (p q : Poly K d) (R : Poly K 2) :
    aeval (fun i : Fin 2 => if i.val = 0 then res S p else res S q) R = 0 ↔
      ∀ x ∈ S, eval (fun i : Fin 2 => if i.val = 0 then eval x p else eval x q) R = 0 := by
  let f : Fin 2 → Poly K d := fun i => if i.val = 0 then p else q
  have hf : (fun i : Fin 2 => if i.val = 0 then res S p else res S q) =
      fun i => res S (f i) := by funext i; dsimp [f]; split <;> rfl
  rw [hf,← comp_aeval_apply,res_zero]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  have he : (fun i : Fin 2 => if i.val = 0 then eval x p else eval x q) =
      fun i => aeval x (f i) := by funext i; dsimp [f]; split <;> rfl
  rw [he]
  exact Iff.of_eq (congrArg (· = 0) (comp_aeval_apply f (aeval x) R))

lemma trdeg_le_one_iff_pair (A : Type) [CommRing A] [Algebra K A] :
    trdeg K A ≤ 1 ↔ ∀ x : Fin 2 → A, ¬ AlgebraicIndependent K x := by
  constructor
  · intro h x hx
    have h' := hx.cardinalMk_le_trdeg.trans h
    norm_num at h'
  intro h
  refine ciSup_le' fun s => Cardinal.mk_le_one_iff_set_subsingleton.mpr ?_
  intro x hx y hy
  by_contra hne
  let f : Fin 2 → s.val := fun i => if i.val = 0 then ⟨x,hx⟩ else ⟨y,hy⟩
  have hi : Function.Injective f := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp [f,hne,Ne.symm hne] at he ⊢
  have hs : AlgebraicIndependent K (fun i : s.val => (i:A)) := s.property
  exact h _ (hs.comp f hi)

theorem dimension_iff_trdeg (S : Set (Vec K d)) :
    AlgebraicDimensionLEOne S ↔ trdeg K (CoordRing S) ≤ 1 := by
  rw [trdeg_le_one_iff_pair]
  constructor
  · intro h f hf
    obtain ⟨p,hp⟩ := Ideal.Quotient.mkₐ_surjective K (equations S) (f 0)
    obtain ⟨q,hq⟩ := Ideal.Quotient.mkₐ_surjective K (equations S) (f 1)
    have he : f = fun i => if i.val = 0 then res S p else res S q := by
      funext i
      fin_cases i
      · exact hp.symm
      exact hq.symm
    obtain ⟨R,hr,hR⟩ := h p q
    rw [he] at hf
    exact hr ((algebraicIndependent_iff.mp hf) R ((pair_vanish _ _ _ _).mpr hR))
  intro h p q
  have hn := h (fun i => if i.val = 0 then res S p else res S q)
  rw [algebraicIndependent_iff] at hn
  push_neg at hn
  obtain ⟨R,hR,hr⟩ := hn
  exact ⟨R,hr,(pair_vanish _ _ _ _).mp hR⟩

end RDS
