import RationalDistance.FiberPower

/-! Evaluation of a dominant rational map on an affine fiber.
A single denominator works for all coordinates. Pullbacks of regular
functions are treated by polynomial induction, without an assumption
that a dense set meets the inverse image of the complement. -/
noncomputable section
namespace RDS.Ultra
open Set MvPolynomial
variable {d r : ℕ} {S : Set (Vec F d)} {W : NumberChart}

/-- Functions on a product with coefficients in the extension field.
The generic value is in a common overfield of the component. -/
structure FiberRing (S : Set (Vec F d)) (r : ℕ) (W : NumberChart) where
  R : Type
  [ring : CommRing R]
  Ω : Type
  [field : Field Ω]
  generic : R →+* Ω
  regular : Function.Injective generic
  coeff : W.L →+* R
  evalAt : (Fin r → S) → R →+* Ext W.L
  constants : ∀ a c, evalAt a (coeff c) = diag c
  emb : F →+* Ω
  y : Fin r → Vec Ω d
  lies : ∀ i, y i ∈ geometric emb S
  expr : R → (Fin r → Vec Ω d) → Ω
  poly : ∀ f, Separate (expr f)
  genericPoint : ∀ f, expr f y = generic f
  evaluation : ∀ f a, evalAt a f = 0 → expr f (fun i => emb ∘ (a i).val) = 0

attribute [instance] FiberRing.ring FiberRing.field

theorem FiberRing.open_set (B : FiberRing S r W) (f : B.R) (hf : B.generic f ≠ 0) :
    ∃ U : BasicOpen S r, ∀ a, U.mem a → B.evalAt a f ≠ 0 := by
  have hn : B.expr f B.y ≠ 0 := by rwa [B.genericPoint]
  exact ⟨⟨B.Ω,B.emb,B.expr f,B.poly f,B.y,B.lies,hn⟩,
    fun a ha he => ha (B.evaluation f a he)⟩

/-- Dominance on the total space is encoded by the kernel of the map
to the function field. Only an injection of that field into the field
of the geometric generic fiber is required. -/
structure DominantFractions (B : FiberRing S r W) where
  den : B.R
  num : Vec B.R W.n
  valid : B.generic den ≠ 0
  kernel : ∀ P : Poly W.L W.n,
    eval₂ (B.generic.comp B.coeff) (fun i => B.generic (num i) / B.generic den) P = 0 ↔
      P ∈ W.ideal

variable {B : FiberRing S r W} (ψ : DominantFractions B)

def DominantFractions.value (a : Fin r → S) : Vec (Ext W.L) W.n :=
  fun i => B.evalAt a (ψ.num i) / B.evalAt a ψ.den

/-- Polynomial evaluation commutes with specializing a tuple of
fractions wherever the denominator remains a unit. -/
def Represents (ψ : DominantFractions B) (P : Poly W.L W.n) (n : ℕ) (p : B.R) :=
  ∀ (E : Type) [Field E] (f : B.R →+* E), f ψ.den ≠ 0 →
    eval₂ (f.comp B.coeff) (fun i => f (ψ.num i) / f ψ.den) P = f p / f ψ.den ^ n

theorem clear_denominators (ψ : DominantFractions B) (P : Poly W.L W.n) :
    ∃ (n : ℕ) (p : B.R), Represents ψ P n p := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,B.coeff c,fun E _ f _ => ?_⟩
    simp
  | add P Q hp hq =>
    obtain ⟨n,p,hp⟩ := hp
    obtain ⟨m,q,hq⟩ := hq
    refine ⟨n+m,p*ψ.den^m+q*ψ.den^n,fun E _ f hf => ?_⟩
    rw [eval₂_add,hp E f hf,hq E f hf,map_add,map_mul,map_mul,map_pow,map_pow,pow_add]
    field_simp
  | mul_X P i hp =>
    obtain ⟨n,p,hp⟩ := hp
    refine ⟨n+1,p*ψ.num i,fun E _ f hf => ?_⟩
    rw [eval₂_mul,eval₂_X,hp E f hf,map_mul,pow_succ,div_mul_div_comm]

theorem DominantFractions.reduce (P : Poly W.L W.n) :
    ∃ p : B.R, (P ∈ W.ideal ↔ B.generic p = 0) ∧ ∀ a, B.evalAt a ψ.den ≠ 0 →
      (eval₂ diag (ψ.value a) P = 0 ↔ B.evalAt a p = 0) := by
  obtain ⟨n,p,hp⟩ := clear_denominators ψ P
  refine ⟨p,?_,fun a ha => ?_⟩
  · rw [← ψ.kernel, hp _ B.generic ψ.valid,div_eq_zero_iff]
    simp [pow_ne_zero _ ψ.valid]
  have hc : (B.evalAt a).comp B.coeff = diag := RingHom.ext (B.constants a)
  unfold DominantFractions.value
  rw [← hc,hp _ (B.evalAt a) ha,div_eq_zero_iff]
  simp [pow_ne_zero _ ha]

def DominantFractions.chart : MapChart S r W where
  domain a := B.evalAt a ψ.den ≠ 0
  value := ψ.value
  maps := by
    intro a ha P hp
    obtain ⟨p,h,h'⟩ := ψ.reduce P
    have hz : p = 0 := B.regular ((h.mp (Ideal.subset_span hp)).trans (map_zero _).symm)
    exact (h' a ha).mpr (by rw [hz,map_zero])

theorem DominantFractions.dominant (P : Poly W.L W.n) (hp : P ∉ W.ideal) :
    ψ.chart.meets P := by
  obtain ⟨p,h,h'⟩ := ψ.reduce P
  obtain ⟨U,hu⟩ := B.open_set (ψ.den*p) (by
    rw [map_mul]
    exact mul_ne_zero ψ.valid (mt h.mpr hp))
  refine ⟨U,fun a ha => ?_⟩
  have hn := hu a ha
  rw [map_mul] at hn
  have hd := left_ne_zero_of_mul hn
  exact ⟨hd,mt (h' a hd).mp (right_ne_zero_of_mul hn)⟩

end RDS.Ultra

