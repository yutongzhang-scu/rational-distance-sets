import RationalDistance.SectionKernel
import RationalDistance.LocalExtension

/-! Growth and simultaneous restriction to the thickened bad loci. -/
noncomputable section
namespace RDS.Moving
open Module
variable {K : Type} [Field K] {m k : ℕ}

/-- Section spaces and linear restrictions. The source and targets need not
come with bases, and the targets may have differing dimensions. -/
structure System (K : Type) [Field K] (m : ℕ) where
  V : Type
  [group : AddCommGroup V]
  [moduleV : Module K V]
  [fd : FiniteDimensional K V]
  W : Fin m → Type
  [groupW : ∀ i, AddCommGroup (W i)]
  [moduleW : ∀ i, Module K (W i)]
  [fdW : ∀ i, FiniteDimensional K (W i)]
  restrict : ∀ i, V →ₗ[K] W i

attribute [instance] System.group System.moduleV System.fd System.groupW System.moduleW System.fdW

def System.vanish (A : System K m) (v : A.V) := ∀ i, A.restrict i v = 0

/-- A lower estimate on a fixed twist of mD₀ transfers by multiplication
with a nonzero section of the correcting twist. All constants are integral. -/
def Lower (A : System K m) (k c : ℕ) :=
  ∃ (n : ℕ) (f : (Fin n → K) →ₗ[K] A.V), Function.Injective f ∧ m^k ≤ c * n

/-- A uniform upper estimate on restriction spaces with twist (m+1)H
transfers by injection. Increasing the constant absorbs the shift by one. -/
def Upper (A : System K m) (k b : ℕ) :=
  ∀ i, ∃ (n : ℕ) (f : A.W i →ₗ[K] (Fin n → K)), Function.Injective f ∧ n ≤ b * m^(k-2)

theorem sections (hk : 2 ≤ k) (A : System K m) {b c : ℕ} (hm : c*b < m)
    (hl : Lower A k c) (hu : Upper A k b) :
    ∃ v : A.V, v ≠ 0 ∧ A.vanish v := by
  obtain ⟨n,f,hi,hn⟩ := hl
  have hsource : m^k ≤ c * finrank K A.V :=
    hn.trans (Nat.mul_le_mul_left c (by simpa using LinearMap.finrank_le_finrank_of_injective hi))
  have htarget (i : Fin m) : finrank K (A.W i) ≤ b*m^(k-2) := by
    obtain ⟨s,g,hg,hs⟩ := hu i
    exact le_trans (by simpa using LinearMap.finrank_le_finrank_of_injective hg :
      finrank K (A.W i) ≤ s) hs
  apply exists_nonzero_in_common_kernel_of_finrank_sum_lt A.W A.restrict
  apply Nat.lt_of_mul_lt_mul_left (a := c)
  have hp : 0 < m := Nat.zero_lt_of_lt hm
  calc
    _ ≤ c * ∑ _ : Fin m, b*m^(k-2) := Nat.mul_le_mul_left c
      (Finset.sum_le_sum fun i _ => htarget i)
    _ = (c*b) * (m * m^(k-2)) := by simp; ring
    _ < m * (m * m^(k-2)) := Nat.mul_lt_mul_of_pos_right hm (by positivity)
    _ = m^k := by
      rw [← mul_assoc,← sq,← pow_add,Nat.add_sub_of_le hk]
    _ ≤ _ := hsource

/-- A noetherian affine chart in the relative product. Its ideals are the
product of the bad ideals and the relative Jacobian ideal. -/
structure ChartIdeals where
  R : Type
  [ring : CommRing R]
  [noeth : IsNoetherianRing R]
  P : Ideal R
  J : Ideal R

attribute [instance] ChartIdeals.ring ChartIdeals.noeth

def ChartIdeals.Transverse (A : ChartIdeals) : Prop :=
  ∀ p : Ideal A.R, p.IsPrime → A.J ≤ p → A.P ≤ p

theorem radical_power (A : ChartIdeals) (h : A.Transverse) :
    ∃ l : ℕ, A.P^l ≤ A.J := by
  have hr : A.P ≤ A.J.radical := by
    rw [Ideal.radical_eq_sInf]
    exact le_sInf fun p hp => h p hp.2 hp.1
  exact Ideal.exists_pow_le_of_le_radical_of_fg hr (IsNoetherian.noetherian _)

theorem uniform_power {ι : Type} [Fintype ι] (A : ι → ChartIdeals)
    (h : ∀ i, (A i).Transverse) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ i, (A i).P^q ≤ (A i).J := by
  choose l hl using fun i => radical_power _ (h i)
  refine ⟨Finset.univ.sup l + 1,Nat.succ_pos _,fun i => ?_⟩
  exact (Ideal.pow_le_pow_right (Nat.le_succ_of_le
    (Finset.le_sup (f := l) (Finset.mem_univ i)))).trans (hl i)

end RDS.Moving
