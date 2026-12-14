import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

/-! # A linear-algebra step for prescribed vanishing

The geometric argument in Proposition 2.1 bounds the rank of a simultaneous
restriction map by the sum of the dimensions of its target spaces. This file
formalizes the resulting finite-dimensional linear-algebra implication. The
geometric estimates on the restriction spaces are separate inputs and are not
claimed here.
-/

namespace RDS

theorem exists_nonzero_in_common_kernel_of_finrank_sum_lt
    {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {ι : Type*} [Fintype ι]
    (W : ι → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    [∀ i, FiniteDimensional K (W i)]
    (restriction : ∀ i, V →ₗ[K] W i)
    (hsmall : (∑ i, Module.finrank K (W i)) < Module.finrank K V) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, restriction i v = 0 := by
  let simultaneous : V →ₗ[K] ∀ i, W i := LinearMap.pi restriction
  have hker : LinearMap.ker simultaneous ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by
      rw [Module.finrank_pi_fintype]
      exact hsmall)
  have hexists : ∃ v : V, v ∈ LinearMap.ker simultaneous ∧ v ≠ 0 := by
    rw [← Submodule.ne_bot_iff]
    exact hker
  obtain ⟨v, hvker, hv⟩ := hexists
  refine ⟨v, hv, ?_⟩
  intro i
  have hzero : simultaneous v = 0 := hvker
  have hi := congrFun hzero i
  simpa [simultaneous] using hi

end RDS
