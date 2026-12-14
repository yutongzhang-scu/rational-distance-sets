import RationalDistance.LocalDivision
import RationalDistance.CoordinateRing
import Mathlib.RingTheory.Valuation.ValuationRing
noncomputable section
namespace RDS
open MvPolynomial
variable {K : Type} [Field K] {d : ℕ} {S : Set (Vec K d)}

def idealDenominators (I : Ideal (Poly K d)) (x : Vec K d) : Submonoid (Poly K d ⧸ I) where
  carrier := {z | ∃ p, eval x p ≠ 0 ∧ Ideal.Quotient.mkₐ K I p = z}
  one_mem' := ⟨1,by simp,by simp⟩
  mul_mem' := by
    rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact ⟨p*q,by rw [map_mul]; exact mul_ne_zero hp hq,map_mul _ _ _⟩

def denominators (S : Set (Vec K d)) (x : Vec K d) := idealDenominators (equations S) x

def ValuationStalks (S : Set (Vec K d)) : Prop :=
  ∀ x ∈ S, PreValuationRing (Localization (denominators S x))

theorem ValuationStalks.division (h : ValuationStalks S) : LocalDivision S := by
  intro x hx A B
  let M := denominators S x
  let L := Localization M
  let f := algebraMap (CoordRing S) L
  letI : PreValuationRing L := h x hx
  have aux (P Q : Poly K d) (z : L) (hz : f (res S Q) * z = f (res S P)) :
      ∃ C D, eval x D ≠ 0 ∧ Vanishes S (P*D-Q*C) := by
    obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj M z
    obtain ⟨C,hC⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨D,hD,hd⟩ := b.property
    have eq : f (res S (P*D)) = f (res S (Q*C)) := by
      change z * f b.val = f a at he
      change res S C = a at hC
      rw [map_mul,map_mul,map_mul,map_mul,hd,hC,← hz,mul_assoc,he]
    obtain ⟨c,hc⟩ := (IsLocalization.eq_iff_exists M L).mp eq
    obtain ⟨U,hu,hu'⟩ := c.property
    refine ⟨C*U,D*U,by rw [map_mul]; exact mul_ne_zero hD hu,?_⟩
    rw [← res_zero,map_sub,sub_eq_zero,← mul_assoc,← mul_assoc Q,map_mul _ (P*D) U,map_mul _ (Q*C) U,hu',mul_comm,mul_comm _ c.val]
    exact hc
  obtain ⟨z,hz|hz⟩ := PreValuationRing.cond (f (res S A)) (f (res S B))
  · exact Or.inr (aux B A z hz)
  · exact Or.inl (aux A B z hz)
end RDS
