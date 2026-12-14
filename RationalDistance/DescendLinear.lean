import RationalDistance.Taylor
import RationalDistance.FiniteFields
import Mathlib.Algebra.MvPolynomial.Funext

/-! Linear extraction of equations under extension of constants.
No density of rational points is needed. -/
noncomputable section
namespace RDS.Chord
open Set MvPolynomial Filter
variable {K L : Type} [Field K] [Field L] [Algebra K L] {d : ℕ}

theorem extract_equation (I : Ideal (Poly K d)) (f : L →ₗ[K] K)
    (P : Poly L d) (hp : P ∈ Ideal.map (MvPolynomial.map (algebraMap K L)) I) :
    ∃ q ∈ I, ∀ x : Vec K d, eval x q = f (eval (algebraMap K L ∘ x) P) := by
  let e := algebraMap K L
  suffices ∀ Q : Poly L d, ∃ q ∈ I, ∀ x : Vec K d,
      eval x q = f (eval (e ∘ x) (Q * P)) by
    simpa using this 1
  change P ∈ Submodule.span (Poly L d) (MvPolynomial.map e '' (I : Set (Poly K d))) at hp
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨u,hu,rfl⟩ := h
    intro Q
    obtain ⟨n,b,q,_,he⟩ := coefficient_blocks (K := K) Q
    refine ⟨∑ i, (C (f (b i)) * q i) * u,
      I.sum_mem (fun i _ => I.mul_mem_left _ hu),?_⟩
    intro x
    rw [he,Finset.sum_mul,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hs (a : K) (z : L) : f (z * e a) = f z * a := by
      rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
    simp only [map_mul,eval_C,eval_map,← eval₂_comp,e]
    rw [hs,hs]
  | zero => intro Q; exact ⟨0,I.zero_mem,by simp⟩
  | add p q _ _ h₁ h₂ =>
    intro Q
    obtain ⟨u,hu,eu⟩ := h₁ Q
    obtain ⟨v,hv,ev⟩ := h₂ Q
    exact ⟨u+v,I.add_mem hu hv,fun x => by rw [map_add,eu,ev,mul_add,map_add,map_add]⟩
  | smul a p _ h =>
    intro Q
    simpa only [smul_eq_mul,mul_assoc] using h (Q*a)

def affineGraphSpan (I : Ideal (Poly K d)) (h : Poly K d) (v : Ambient L d) : Prop :=
  ∀ (f : L →ₗ[K] K) (ℓ : Ambient K d →ₗ[K] K) (P : Poly K d), P ∈ I →
    (∀ x, eval x P = ℓ (graph h (RingHom.id K) x)) → ℓ (coord f v) = 0

variable [LinearOrder K] [IsStrictOrderedRing K] {G : Gram K d}

theorem radical_at_one_point (hg : Positive G) (I : Ideal (Poly K d))
    (p : Vec K d) (hp : ∀ P ∈ I, eval p P = 0) (hu : distPoly G p ∉ I)
    (v : Ambient K d)
    (hv : ∀ (ℓ : Ambient K d →ₗ[K] K) (P : Poly K d), P ∈ I →
      (∀ x, eval x P = ℓ (graph (distPoly G 0) (RingHom.id K) x)) → ℓ v = 0)
    (hz : hyperplanePoly G v ∈ I) : v = 0 := by
  have h₁ : pair G v (w G p) = 0 := by rw [← hyperplanePoly_eval]; exact hp _ hz
  have h₂ : pair G v v = 0 := by
    apply hv (bilinear G v) _ hz
    intro x
    rw [hyperplanePoly_eval,graph_quad]; rfl
  have eq := tangent_radical hg p v h₂ h₁
  have e : hyperplanePoly G v = C v.1 * distPoly G p := by
    apply MvPolynomial.funext
    intro x
    rw [hyperplanePoly_eval,map_mul,eval_C,eval_distPoly,← distance G hg.1]
    have hscale := congrArg (fun u => pair G u (w G x)) eq
    change pair G v _ = pair G (v.1 • w G p) _ at hscale
    rw [hscale]
    change (bilinear G _ _) = _
    rw [map_smul]
    change v.1 * pair G (w G p) (w G x) = _
    simp only [pair,polar G hg.1 p x, w]
    ring
  by_cases hs : v.1 = 0
  · exact eq.trans (by rw [hs,zero_smul])
  exfalso
  rw [e] at hz
  have h := I.mul_mem_left (C v.1⁻¹) hz
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hs,map_one,one_mul] at h
  exact hu h

theorem avoids_single_point [IsAlgClosed L]
    (hg : Positive G) (I : Ideal (Poly K d)) (p : Vec K d)
    (hp : ∀ P ∈ I, eval p P = 0) (hu : distPoly G p ∉ I)
    {S : Set (Vec L d)} (hs : PrimeEquations S)
    (he : equations S = Ideal.map (MvPolynomial.map (algebraMap K L)) I)
    (v : Ambient L d) (hv : v ≠ 0) (hw : affineGraphSpan I (distPoly G 0) v) :
    ∀ᶠ a in (zGeneral hs).generic 1,
      pair (G.map (algebraMap K L)) v (w (G.map (algebraMap K L)) (a 0)) ≠ 0 := by
  let P := hyperplanePoly (G.map (algebraMap K L)) v
  have h : ¬ Vanishes S P := by
    intro h
    change P ∈ equations S at h
    rw [he] at h
    apply hv
    apply ambient_zero (K := K)
    intro f
    obtain ⟨q,hq,hf⟩ := extract_equation I f P h
    have e : hyperplanePoly G (coord f v) = q := by
      apply MvPolynomial.funext
      intro x
      rw [hf, hyperplanePoly_eval]
      unfold P
      rw [hyperplanePoly_eval,project_pair]
    apply radical_at_one_point hg I p hp hu _ (hw f)
    rwa [e]
  simpa only [P,hyperplanePoly_eval] using principal_hit hs P h

end RDS.Chord
