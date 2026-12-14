import RationalDistance.WeierstrassFractions
import Mathlib.Order.Filter.Germ.Basic

/-! A rational function on an affine integral curve is a well-defined
function on its dense set of rational points modulo a finite subset.
This gives a ring homomorphism from the *whole* function field. -/
noncomputable section
namespace RDS.CurveSet
open Filter Set MvPolynomial
variable {K : Type} [Field K] {d : ℕ} {S : Set (Vec K d)} (h : CurveSet S)

abbrev Values (S : Set (Vec K d)) := Germ (cofinite : Filter S) K
abbrev vals (S : Set (Vec K d)) := Germ.coeRingHom (cofinite : Filter S) (R := K)

def regularValues (S : Set (Vec K d)) : CoordRing S →+* Values S :=
  Ideal.Quotient.lift (equations S)
    ((vals S).comp (Pi.ringHom fun x : S => eval x.val)) (by
      intro p hp
      change vals S (fun x => eval x.val p) = 0
      rw [show (fun x : S => eval x.val p) = 0 from funext fun x => hp _ x.property,map_zero])

include h in
theorem regular_units : letI := h.2.1.isPrime
    ∀ t : nonZeroDivisors (CoordRing S), IsUnit (regularValues S t) := by
  letI := h.2.1.isPrime
  intro t
  obtain ⟨z,hz⟩ := t
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective z
  have hn : ¬ Vanishes S P := fun he => (mem_nonZeroDivisors_iff_ne_zero.mp hz)
    (Ideal.Quotient.eq_zero_iff_mem.mpr he)
  let f : S → K := fun x => eval x.val P
  have he : ∀ᶠ x in (cofinite : Filter S), f x ≠ 0 := by
    rw [eventually_cofinite]
    apply ((h.finite_zero P hn).preimage (Subtype.val_injective.injOn (s := _))).subset
    exact fun x hx => ⟨x.property,not_not.mp hx⟩
  change IsUnit (vals S f)
  have eq : vals S f * vals S f⁻¹ = 1 := by
    rw [← map_mul,← map_one (vals S)]
    apply Germ.coe_eq.mpr
    exact he.mono fun x hx => mul_inv_cancel₀ hx
  exact ⟨⟨_,_,eq,(mul_comm _ _).trans eq⟩,rfl⟩

def functions : letI := h.2.1.isPrime
    FractionRing (CoordRing S) →+* Values S :=
  letI := h.2.1.isPrime
  IsLocalization.lift h.regular_units

theorem coordinate (i : Fin d) : letI := h.2.1.isPrime
    h.functions (algebraMap (CoordRing S) _ (res S (X i))) = vals S (fun x => x.val i) := by
  letI := h.2.1.isPrime
  rw [functions,IsLocalization.lift_eq]
  change vals S (fun x => eval x.val (X i)) = _
  simp

theorem constants (c : K) : letI := h.2.1.isPrime
    h.functions (algebraMap K _ c) = vals S (fun _ => c) := by
  letI := h.2.1.isPrime
  rw [IsScalarTower.algebraMap_apply K (CoordRing S) (FractionRing (CoordRing S)),functions,
    IsLocalization.lift_eq]
  change vals S (fun x => eval x.val (C c)) = _
  simp

private theorem map_polynomial {E : Type} [Field E] [Algebra K E] (f : E →+* Values S)
    (hc : ∀ c, f (algebraMap K E c) = vals S (fun _ => c)) (x : E) (u : S → K)
    (hx : f x = vals S u) (p : Polynomial K) :
    f (Polynomial.aeval x p) = vals S (fun t => p.eval (u t)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add,hp,hq,← map_add]
    simp [Pi.add_def]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_C,
      Polynomial.aeval_X,map_mul,map_pow,hc,hx,← map_pow,← map_mul]
    simp [Pi.mul_def,Pi.pow_def]

theorem polynomial : letI := h.2.1.isPrime
    ∀ (x : FractionRing (CoordRing S)) (u : S → K), h.functions x = vals S u →
    ∀ p : Polynomial K, h.functions (Polynomial.aeval x p) =
      vals S (fun t => p.eval (u t)) := by
  letI := h.2.1.isPrime
  exact map_polynomial h.functions h.constants

theorem generically_ne : letI := h.2.1.isPrime
    ∀ (x : FractionRing (CoordRing S)), x ≠ 0 → ∀ u : S → K, h.functions x = vals S u →
      ∀ᶠ t in cofinite, u t ≠ 0 := by
  letI := h.2.1.isPrime
  intro x hx u he
  obtain ⟨v,hv⟩ : ∃ v, h.functions x⁻¹ = vals S v :=
    Germ.inductionOn (h.functions x⁻¹) fun v => ⟨v,rfl⟩
  have hh : vals S (u*v) = vals S 1 := by
    rw [map_mul,← he,← hv,← map_mul,mul_inv_cancel₀ hx,map_one,map_one]
  have he' : u*v =ᶠ[cofinite] 1 := Germ.coe_eq.mp hh
  filter_upwards [he'] with t ht
  exact left_ne_zero_of_mul (show u t * v t ≠ 0 from
    (show u t * v t = 1 from ht).symm ▸ one_ne_zero)

end RDS.CurveSet
