import RationalDistance.OddCover
import RationalDistance.ArcSpan

/-! Effective divisors on a product, restricted to a moving fiber.
The same component list and multiplicities are used for every subcycle. -/
noncomputable section
namespace RDS.Birational
open Filter Finset
variable {L R A : Type} [Field L] [Field R] [Algebra L R] {k n : ℕ}
    {Y : Model L R k} {U : GeneralTuples A}

/-- The locus on which a prime component fails to be smooth over the
parameter or two distinct prime components meet has codimension at
least two. Dimension is measured on the reduced closed locus.
The harmless zero assigned to an empty fiber is used only for k ≥ 2. -/
structure SmallLocus (U : GeneralTuples A) (k : ℕ) where
  total : ℕ
  fiber : A → ℕ
  small : total + 2 ≤ k+k
  generic : ∀ᶠ a in U.generic 1, fiber (a 0) = 0 ∨ fiber (a 0) + k ≤ total

theorem SmallLocus.no_prime (Z : SmallLocus U k) (hk : 2 ≤ k) :
    ∀ᶠ a in U.generic 1, Z.fiber (a 0) + 2 ≤ k := by
  filter_upwards [Z.generic] with a ha
  have := Z.small
  omega

def oddWeights (m : Fin n → ℕ) := fun i => m i % 2

/-- For each component, its pullbacks to fibers are recorded on
divisorial valuations of the base. 'bad' bounds the nonsmooth locus,
and 'meet' bounds the intersection of *different* components. -/
structure Cycles (Y : Model L R k) (U : GeneralTuples A) (n : ℕ) where
  coeff : Fin n → A → Y.V → ℕ
  bad : Fin n → SmallLocus U k
  meet : ∀ i j : Fin n, i ≠ j → SmallLocus U k
  multiple : ∀ i, ∀ᶠ a in U.generic 1, ∀ v, Y.log v = 1 →
    1 < coeff i (a 0) v → k ≤ (bad i).fiber (a 0) + 1
  common : ∀ i j (hne : i ≠ j), ∀ᶠ a in U.generic 1, ∀ v, Y.log v = 1 →
    0 < coeff i (a 0) v → 0 < coeff j (a 0) v →
    k ≤ (meet i j hne).fiber (a 0) + 1

namespace Cycles
variable (C : Cycles Y U n)

def cycle (m : Fin n → ℕ) (a : A) (v : Y.V) : ℤ :=
  ∑ i, (m i : ℤ) * C.coeff i a v

def SimpleAt (a : A) (v : Y.V) : Prop :=
  (∀ i, C.coeff i a v ≤ 1) ∧
  ∀ i j, 0 < C.coeff i a v → 0 < C.coeff j a v → i = j

theorem general_simple (hk : 2 ≤ k) :
    ∀ᶠ a in U.generic 1, ∀ v, Y.log v = 1 → C.SimpleAt (a 0) v := by
  have h₁ : ∀ᶠ a in U.generic 1, ∀ i v, Y.log v = 1 → C.coeff i (a 0) v ≤ 1 := by
    rw [eventually_all]
    intro i
    filter_upwards [(C.bad i).no_prime hk,C.multiple i] with a h h' v hv
    exact le_of_not_gt fun hg => by have := h' v hv hg; omega
  have h₂ : ∀ᶠ a in U.generic 1, ∀ i j v, Y.log v = 1 →
      0 < C.coeff i (a 0) v → 0 < C.coeff j (a 0) v → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact .of_forall fun _ _ _ _ _ => he
    filter_upwards [(C.meet i j he).no_prime hk,C.common i j he] with a h h' v hv hi hj
    have := h' v hv hi hj
    omega
  filter_upwards [h₁,h₂] with a hu he v hv
  exact ⟨fun i => hu i v hv,fun i j => he i j v hv⟩

theorem odd_order {a : A} {v : Y.V} (m : Fin n → ℕ) (hs : C.SimpleAt a v)
    (hp : 0 < C.cycle (oddWeights m) a v) : Odd (C.cycle m a v) := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, 0 < C.coeff j a v := by
    by_contra! h
    have e : ∀ i, C.coeff i a v = 0 := fun i => Nat.eq_zero_of_le_zero (h i)
    simp [cycle,e] at hp
  have hj' : C.coeff j a v = 1 := le_antisymm (hs.1 j) hj
  have he (w : Fin n → ℕ) : C.cycle w a v = w j := by
    unfold cycle
    rw [sum_eq_single j]
    · simp [hj']
    · intro i _ hi
      have hz : C.coeff i a v = 0 :=
        Nat.eq_zero_of_le_zero (le_of_not_gt fun hn => hi (hs.2 i j hn hj))
      simp [hz]
    · simp
  rw [he] at hp ⊢
  unfold oddWeights at hp
  refine ⟨((m j / 2 : ℕ) : ℤ),?_⟩
  omega

end Cycles
end RDS.Birational
