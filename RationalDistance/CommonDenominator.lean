import RationalDistance.GenericFiber
import Mathlib.RingTheory.Localization.FractionRing

noncomputable section
namespace RDS.Ultra
open MvPolynomial Finset
variable {d r : ℕ} {S : Set (Vec F d)} {W : NumberChart}
structure RationalCoordinates (B : FiberRing S r W) where
  x : Vec B.Ω W.n
  regular : ∀ i, ∃ a b : B.R, B.generic b ≠ 0 ∧ x i = B.generic a / B.generic b
  kernel : ∀ P : Poly W.L W.n, eval₂ (B.generic.comp B.coeff) x P = 0 ↔ P ∈ W.ideal

theorem RationalCoordinates.common {B : FiberRing S r W} (T : RationalCoordinates B) :
    Nonempty (DominantFractions B) := by
  classical
  choose a b hb ha using T.regular
  let D := ∏ i, b i
  let N := fun i => a i * ∏ j ∈ univ.erase i, b j
  have hd : B.generic D ≠ 0 := by
    unfold D
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun i _ => hb i
  have he : (fun i => B.generic (N i) / B.generic D) = T.x := by
    funext i
    rw [ha,div_eq_div_iff hd (hb i),← map_mul,← map_mul]
    apply congrArg B.generic
    unfold N D
    rw [mul_assoc,prod_erase_mul _ _ (mem_univ i)]
  refine ⟨⟨D,N,hd,?_⟩⟩
  intro P
  rw [he]
  exact T.kernel P
structure ChartEmbedding (B : FiberRing S r W) where
  map : (Poly W.L W.n ⧸ W.ideal) →+* B.Ω
  inj : Function.Injective map
  constants : ∀ c, map (Ideal.Quotient.mk W.ideal (C c)) = B.generic (B.coeff c)
  fractions : ∀ i : Fin W.n, ∃ a b : B.R, B.generic b ≠ 0 ∧
    map (Ideal.Quotient.mk W.ideal (X i)) = B.generic a / B.generic b

def ChartEmbedding.coords {B : FiberRing S r W} (T : ChartEmbedding B) :
    RationalCoordinates B where
  x i := T.map (Ideal.Quotient.mk W.ideal (X i))
  regular := T.fractions
  kernel := by
    intro P
    let q := Ideal.Quotient.mk W.ideal
    let x := fun i => T.map (q (X i))
    have he : eval₂ (B.generic.comp B.coeff) x P = T.map (q P) := by
      induction P using MvPolynomial.induction_on with
      | C c => rw [eval₂_C]; exact (T.constants c).symm
      | add p t hp ht => rw [eval₂_add,hp,ht,map_add,map_add]
      | mul_X p i hp => rw [eval₂_mul,hp,eval₂_X,map_mul,map_mul]
    change eval₂ (B.generic.comp B.coeff) x P = 0 ↔ _
    rw [he,map_eq_zero_iff T.map T.inj]
    exact Ideal.Quotient.eq_zero_iff_mem

instance FiberRing.domain (B : FiberRing S r W) : IsDomain B.R :=
  Function.Injective.isDomain B.generic B.regular

structure FractionEmbedding (B : FiberRing S r W) where
  map : (Poly W.L W.n ⧸ W.ideal) →+* FractionRing B.R
  inj : Function.Injective map
  constants : ∀ c, map (Ideal.Quotient.mk W.ideal (C c)) =
    algebraMap B.R (FractionRing B.R) (B.coeff c)

def FractionEmbedding.chart {B : FiberRing S r W} (T : FractionEmbedding B) :
    ChartEmbedding B := by
  let g : FractionRing B.R →+* B.Ω := IsFractionRing.lift B.regular
  have hg (x : B.R) : g (algebraMap B.R (FractionRing B.R) x) = B.generic x :=
    IsFractionRing.lift_algebraMap B.regular x
  refine ⟨g.comp T.map,g.injective.comp T.inj,?_,?_⟩
  · intro c
    rw [RingHom.comp_apply,T.constants,hg]
  · intro i
    obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (A := B.R)
      (T.map (Ideal.Quotient.mk W.ideal (X i)))
    refine ⟨a,b,?_,?_⟩
    · rw [Ne,map_eq_zero_iff _ B.regular]
      exact nonZeroDivisors.ne_zero hb
    · rw [RingHom.comp_apply,← he,map_div₀,hg,hg]

end RDS.Ultra
