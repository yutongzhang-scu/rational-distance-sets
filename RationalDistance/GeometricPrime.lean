import RationalDistance.Pluriform
/-! Geometric integrality for an affine model with dense rational points.
Expansion in a field basis identifies the base-changed defining ideal. -/
noncomputable section
namespace RDS
open MvPolynomial Set
variable {K L : Type} [Field K] [Field L] {d : ℕ}

theorem coefficient_blocks [Algebra K L] (P : Poly L d) :
    ∃ (n : ℕ) (b : Fin n → L) (q : Fin n → Poly K d),
      LinearIndependent K b ∧ P = ∑ i, C (b i) * map (algebraMap K L) (q i) := by
  classical
  let B := Module.Free.chooseBasis K L
  let I := Module.Free.ChooseBasisIndex K L
  have aux (p : Poly L d) : ∃ q : I →₀ Poly K d,
      p = q.sum fun i a => C (B i) * map (algebraMap K L) a := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨(B.repr c).mapRange C (map_zero _),?_⟩
      rw [Finsupp.sum_mapRange_index (by simp)]
      have h := congrArg (C (σ := Fin d)) (B.linearCombination_repr c).symm
      simpa [Finsupp.linearCombination_apply,Algebra.smul_def,Finsupp.sum,mul_comm] using h
    | add a b ha hb =>
      obtain ⟨u,hu⟩ := ha
      obtain ⟨v,hv⟩ := hb
      refine ⟨u+v,?_⟩
      rw [hu,hv,Finsupp.sum_add_index' (by simp) (by simp [mul_add])]
    | mul_X a j ha =>
      obtain ⟨u,hu⟩ := ha
      refine ⟨u.mapRange (fun p => p * X j) (zero_mul _),?_⟩
      rw [hu,Finsupp.sum_mapRange_index (by simp)]
      simp [Finsupp.sum, Finset.sum_mul, mul_assoc]
  obtain ⟨u,hu⟩ := aux P
  let e := (Fintype.equivFin u.support).symm
  let a := fun i => (e i).val
  refine ⟨_,fun i => B (a i),fun i => u (a i),
    B.linearIndependent.comp a (Subtype.val_injective.comp e.injective),?_⟩
  rw [hu, Finsupp.sum, ← Finset.sum_attach]
  exact (Equiv.sum_comp e (fun i => C (B i.val) * map (algebraMap K L) (u i.val))).symm

theorem eval_blocks [Algebra K L] {n : ℕ} {b : Fin n → L} (hb : LinearIndependent K b)
    (q : Fin n → Poly K d) (x : Vec K d) :
    eval (algebraMap K L ∘ x) (∑ i, C (b i) * map (algebraMap K L) (q i)) = 0 ↔
      ∀ i, eval x (q i) = 0 := by
  simp only [map_sum,map_mul,eval_C,eval_map,← eval₂_comp]
  constructor
  · intro h
    apply Fintype.linearIndependent_iff.mp hb (fun i => eval x (q i))
    simpa [Algebra.smul_def,mul_comm] using h
  intro h
  simp [h]

theorem equations_map (f : K →+* L) (S : Set (Vec K d)) :
    Ideal.map (map f) (equations S) = equations ((fun x => f ∘ x) '' S) := by
  letI := f.toAlgebra
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro P hp
    change Vanishes _ (map f P)
    rintro _ ⟨x,hx,rfl⟩
    rw [eval_map,← eval₂_comp, (show eval x P = 0 from hp x hx),map_zero]
  intro P hp
  obtain ⟨n,b,q,hb,rfl⟩ := coefficient_blocks (K := K) P
  apply Ideal.sum_mem
  intro i _
  apply Ideal.mul_mem_left
  apply Ideal.mem_map_of_mem
  intro x hx
  exact (eval_blocks hb q x).mp (hp _ (mem_image_of_mem _ hx)) i

theorem prime_base_change (f : K →+* L) {S : Set (Vec K d)} (hp : PrimeEquations S) :
    PrimeEquations ((fun x => f ∘ x) '' S) := by
  letI := f.toAlgebra
  refine ⟨fun h => hp.1 ?_,fun P Q h => ?_⟩
  · intro x hx
    have := h _ (mem_image_of_mem _ hx)
    simp at this
  obtain ⟨n,b,p,hb,rfl⟩ := coefficient_blocks (K := K) P
  obtain ⟨m,c,q,hc,rfl⟩ := coefficient_blocks (K := K) Q
  have aux (i : Fin n) (j : Fin m) : Vanishes S (p i) ∨ Vanishes S (q j) := by
    apply hp.2
    intro x hx
    have hh := h _ (mem_image_of_mem _ hx)
    rw [map_mul,mul_eq_zero] at hh ⊢
    exact hh.imp (fun he => (eval_blocks hb p x).mp he i) (fun he => (eval_blocks hc q x).mp he j)
  by_cases h1 : ∀ i, Vanishes S (p i)
  · left
    rintro _ ⟨x,hx,rfl⟩
    exact (eval_blocks hb p x).mpr (fun i => h1 i x hx)
  push_neg at h1
  obtain ⟨i,hi⟩ := h1
  right
  rintro _ ⟨x,hx,rfl⟩
  exact (eval_blocks hc q x).mpr (fun j => ((aux i j).resolve_left hi) x hx)

theorem PrimeEquations.geometric {S : Set (Vec K d)} (hp : PrimeEquations S) :
    Canonical.GeomPrime (equations S) := by
  intro E _ f
  rw [equations_map]
  exact (prime_base_change f hp).isPrime

end RDS


