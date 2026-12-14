import RationalDistance.Completion
import Mathlib.Tactic

/-! Lemma 4.1. Divisors, Picard restriction, and descent of a square root.
The fields K, L, M are the base, constant closure and geometric function field.
R is the local ring at the chosen geometric point. -/
noncomputable section
namespace RDS.Squares
open Set

variable {M : Type} [Field M] {I J : Type}
abbrev Div (ι : Type) := ι →₀ ℤ

/-- Class map for divisors of a proper normal variety over closed constants.
The kernel consists of principal divisors. Functions of divisor zero are
nonzero constants, which have square roots over the closed constants. -/
structure Divisors (M : Type) [Field M] (I P : Type) [AddCommGroup P] where
  ord : Mˣ → Div I
  mul : ∀ a b, ord (a*b) = ord a + ord b
  cls : Div I →+ P
  principal : ∀ D, cls D = 0 ↔ ∃ h, ord h = D
  units : ∀ h, ord h = 0 → ∃ c : Mˣ, h = c^2

variable {P : Type} [AddCommGroup P] (D : Divisors M I P)
lemma Divisors.sq (g : Mˣ) : D.ord (g^2) = D.ord g + D.ord g := by
  rw [pow_two,D.mul]

lemma Divisors.ratio (g h : Mˣ) (he : D.ord g = D.ord (h^2)) :
    ∃ a : Mˣ, g = a^2 := by
  have hz : D.ord (g / h^2) = 0 := by
    apply add_right_cancel (b := D.ord (h^2))
    rw [← D.mul,div_mul_cancel,zero_add,he]
  obtain ⟨c,hc⟩ := D.units _ hz
  exact ⟨c*h,by rw [mul_pow,← hc,div_mul_cancel]⟩

/-- The restriction homomorphism at a fiber where g induces a
nonzero rational function. Pullback need only be defined on divisors
meeting the fiber properly. -/
structure Fiber (M : Type) [Field M] (I P : Type) [AddCommGroup P]
    (D : Divisors M I P) (g : Mˣ) (Q : Type) [AddCommGroup Q] where
  N : Type
  [field : Field N]
  J : Type
  E : Divisors N J Q
  res : P →+ Q
  atFiber : Nˣ
  restrictHalf : ∀ H, D.ord g = H+H →
    ∃ B, E.ord atFiber = B+B ∧ res (D.cls H) = E.cls B

attribute [instance] Fiber.field

variable {Q U : Type} [AddCommGroup Q] [AddCommGroup U] {g : Mˣ}

lemma Fiber.trivial (A : Fiber M I P D g Q) (h : ∃ a, A.atFiber = a^2)
    {H : Div I} (he : D.ord g = H+H) : A.res (D.cls H) = 0 := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨B,hB,hres⟩ := A.restrictHalf H he
  rw [ha,A.E.sq] at hB
  rw [hres,A.E.principal]
  refine ⟨a,Finsupp.ext fun j => ?_⟩
  have := DFunLike.congr_fun hB j
  simp only [Finsupp.add_apply] at this
  omega

/-- Connectedness and see-saw on the product. The restriction of a
torsion bundle defines a morphism into a finite discrete group. -/
structure ProductPicard (P Q U X : Type) [AddCommGroup P] [AddCommGroup Q]
    [AddCommGroup U] [TopologicalSpace X] where
  first : X → P →+ Q
  second : P →+ U
  clopen : ∀ p, p+p = 0 → IsClopen {x | first x p = 0}
  seesaw : ∀ p, (∀ x, first x p = 0) → second p = 0 → p = 0

variable {X : Type} [TopologicalSpace X] [PreconnectedSpace X]

theorem geometric_square (T : ProductPicard P Q U X) (x : X)
    (A : Fiber M I P D g Q) (B : Fiber M I P D g U)
    (hA : A.res = T.first x) (hB : B.res = T.second)
    (he : ∀ i, Even (D.ord g i)) (ha : ∃ a, A.atFiber = a^2)
    (hb : ∃ b, B.atFiber = b^2) : ∃ a : Mˣ, g = a^2 := by
  classical
  let H := (D.ord g).mapRange (fun n => n / 2) (by simp)
  have hh : D.ord g = H+H := by
    ext i
    obtain ⟨a,ha⟩ := he i
    simp only [H,Finsupp.add_apply,Finsupp.mapRange_apply]
    omega
  have hc : D.cls H + D.cls H = 0 := by
    rw [← map_add,← hh,D.principal]
    exact ⟨g,rfl⟩
  have hx : T.first x (D.cls H) = 0 := hA ▸ A.trivial D ha hh
  have hy : T.second (D.cls H) = 0 := hB ▸ B.trivial D hb hh
  have hall := (T.clopen _ hc).eq_univ ⟨x,hx⟩
  obtain ⟨a,h⟩ := (D.principal _).mp (T.seesaw _ (fun z =>
    show z ∈ {w | T.first w (D.cls H) = 0} by rw [hall]; trivial) hy)
  exact D.ratio g a (by rw [D.sq,h,hh])

/-- Local integrality and the fixed-field theorem, separated from the
divisor argument. G can index the absolute Galois group. -/
structure Descent (K M L G : Type) [Field K] [Field M] [Field L] where
  incl : K →+* L
  R : Subring M
  value : R →+* L
  normal : ∀ x : M, x^2 ∈ R → x ∈ R
  act : G → M ≃+* M
  constAct : G → L ≃+* L
  fix : ∀ σ c, constAct σ (incl c) = incl c
  equivariant : ∀ σ (x : R), ∃ y : R, y.val = act σ x.val ∧
    value y = constAct σ (value x)

variable {K L G N : Type} [Field K] [Field L] [Field N]

theorem descend [CharZero L] (T : Descent K M L G) (ι : N →+* M)
    (fixed : ∀ x, (∀ σ, T.act σ x = x) ↔ x ∈ ι.range)
    (f : N) (v : T.R) (hv : v.val = ι f)
    (c : K) (hc : c ≠ 0) (hval : T.value v = (T.incl c)^2)
    (a : M) (ha : ι f = a^2) : ∃ b : N, f = b^2 := by
  have hm : a^2 ∈ T.R := by rw [← ha,← hv]; exact v.property
  let z : T.R := ⟨a,T.normal a hm⟩
  have hz : v = z^2 := Subtype.ext (hv.trans ha)
  have hvz : (T.value z)^2 = (T.incl c)^2 := by rw [← hval,hz,map_pow]

  have hfix : ∀ σ, T.act σ a = a := by
    intro σ
    have he : (T.act σ a)^2 = a^2 := by
      rw [← map_pow,← ha]
      exact (fixed _).mpr ⟨f,rfl⟩ σ
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · exact h
    obtain ⟨y,hy,hy'⟩ := T.equivariant σ z
    have hyz : y = -z := Subtype.ext (hy.trans h)
    rw [hyz,map_neg] at hy'
    have hc' : T.constAct σ (T.value z) = T.value z := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hvz with h1 | h1
      · rw [h1,T.fix]
      rw [h1,map_neg,T.fix]
    rw [hc'] at hy'
    have hv0 : T.value z = 0 := by linear_combination -hy' / 2
    rw [hv0,zero_pow (by decide : 2 ≠ 0)] at hvz
    exact (pow_ne_zero 2 ((map_ne_zero_iff T.incl T.incl.injective).mpr hc) hvz.symm).elim
  obtain ⟨b,hb⟩ := (fixed _).mp hfix
  exact ⟨b,ι.injective (by rw [map_pow,hb,ha])⟩

theorem lemma_4_1 [CharZero L] (T : ProductPicard P Q U X) (x : X)
    (A : Fiber M I P D g Q) (B : Fiber M I P D g U)
    (hA : A.res = T.first x) (hB : B.res = T.second)
    (he : ∀ i, Even (D.ord g i)) (ha : ∃ a, A.atFiber = a^2)
    (hb : ∃ b, B.atFiber = b^2)
    (S : Descent K M L G) (ι : N →+* M)
    (fixed : ∀ a, (∀ σ, S.act σ a = a) ↔ a ∈ ι.range)
    (f : N) (hg : ι f = g.val) (v : S.R) (hv : v.val = ι f)
    (c : K) (hc : c ≠ 0) (hval : S.value v = (S.incl c)^2) :
    ∃ b : N, f = b^2 := by
  obtain ⟨a,h⟩ := geometric_square D T x A B hA hB he ha hb
  exact descend S ι fixed f v hv c hc hval a.val (by rw [hg,h,Units.val_pow_eq_pow_val])

end RDS.Squares
