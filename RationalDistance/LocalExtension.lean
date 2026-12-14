import RationalDistance.Ramification

/-! §2. Local calculation of the bicanonical order at a prime upstairs.
Orders of nonzero regular functions are natural numbers. Denominators
are kept on the opposite side of each inequality. -/

namespace RDS.Moving
open Finset
variable {k : ℕ}

/-- In an adapted basis (du,dy₂,...), only the first column can lose one
order. This is the Leibniz calculation for a wedge of logarithmic forms.
Each `entry` gives a lower bound on the corresponding order. -/
lemma wedge_bound (n : Fin k → ℕ) (u : Fin k) (entry : Fin k → Fin k → ℕ)
    (h : ∀ i j, n i ≤ entry i j + if j = u then 1 else 0)
    (σ : Equiv.Perm (Fin k)) :
    ∑ i, n i ≤ (∑ j, entry (σ j) j) + 1 := by
  have h' := sum_le_sum (s := univ) fun j _ => h (σ j) j
  simpa only [Equiv.sum_comp, sum_add_distrib, sum_ite_eq', mem_univ, if_true] using h'

/-- A nonzero Jacobian minor of order a. The chain rule says the determinant
of the pulled back differentials has order a + dx. The ultrametric inequality
gives a nonzero Leibniz term with no larger order. Bounds on zero entries may
be replaced by arbitrarily large finite numbers. -/
structure Minor (k : ℕ) (den a dx : ℕ) where
  n : Fin k → ℕ
  total : ∑ i, n i = den
  uniformizer : Fin k
  entry : Fin k → Fin k → ℕ
  derivative : ∀ i j, n i ≤ entry i j + if j = uniformizer then 1 else 0
  term : Equiv.Perm (Fin k)
  det : ∑ j, entry (term j) j ≤ a + dx

lemma Minor.bound {den a dx : ℕ} (P : Minor k den a dx) :
    den ≤ a + dx + 1 := by
  rw [← P.total]
  exact (wedge_bound P.n _ P.entry P.derivative P.term).trans (Nat.add_le_add_right P.det 1)

def parts (s : Finset (Fin k)) := s.powerset.filter Finset.Nonempty

lemma part_mem {s t : Finset (Fin k)} : t ∈ parts s ↔ t ⊆ s ∧ t.Nonempty := by
  simp only [parts,mem_filter,mem_powerset]

lemma erase_budget {s : Finset (Fin k)} {i : Fin k} (hi : i ∈ s)
    (a : Finset (Fin k) → ℕ) :
    a s + (parts (s.erase i)).sum a ≤ (parts s).sum a := by
  have hne : s ∉ parts (s.erase i) := fun h =>
    notMem_erase i s ((part_mem.mp h).1 hi)
  rw [← sum_insert hne]
  apply sum_le_sum_of_subset
  intro t ht
  rcases mem_insert.mp ht with rfl | ht
  · exact part_mem.mpr ⟨Subset.rfl,⟨_,hi⟩⟩
  exact part_mem.mpr ⟨(part_mem.mp ht).1.trans (erase_subset _ _),(part_mem.mp ht).2⟩

/-- Recursively cancel a defining equation, until a minor is selected or
there is nothing left to cancel. -/
theorem cancel (s : Finset (Fin k)) (g : Fin k → ℕ)
    (a : Finset (Fin k) → ℕ) (dx : ℕ)
    (hr : s.Nonempty → 1 ≤ dx)
    (h : ∀ t ∈ parts s, (∃ i ∈ t, a t = g i) ∨ Nonempty (Minor k (t.sum g) (a t) dx)) :
    s.sum g ≤ (parts s).sum a + 2*dx := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have hm : s ∈ parts s := part_mem.mpr ⟨Subset.rfl,hs⟩
      rcases h s hm with ⟨i,hi,he⟩ | ⟨P⟩
      · have he' := erase_budget hi a
        have he'' : (s.erase i).sum g + g i = s.sum g := sum_erase_add _ g hi
        have hrec := ih _ (erase_ssubset hi) (fun _ => hr hs)
          (fun t ht => h t (part_mem.mpr
            ⟨(part_mem.mp ht).1.trans (erase_subset _ _),(part_mem.mp ht).2⟩))
        rw [← he'',← he]
        exact (Nat.add_le_add_right hrec _).trans (by
          rw [add_comm _ (a s),← add_assoc]
          exact Nat.add_le_add_right he' _)
      obtain ⟨P⟩ := P
      have hsingle := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hm
      have hd := hr hs
      have hb := P.bound
      calc
        _ ≤ _ := hb
        _ = a s + (dx + 1) := by ring
        _ ≤ _ := Nat.add_le_add hsingle (by omega)
    simp [not_nonempty_iff_eq_empty.mp hs]

/-- Records the local orders before imposing the ramification condition. -/
structure LocalData (k : ℕ) where
  active : Finset (Fin k)
  g : Fin k → ℕ
  bad : Fin k → ℕ
  jac : Finset (Fin k) → ℕ
  dx : ℕ
  index : ℕ
  divisorial : Prop
  different : divisorial → index ≤ dx + 1
  rank : ¬divisorial → ∃ r : ℕ, r + 2 ≤ k ∧ (dx = 0 → k ≤ r + 1)
  generators : ∀ t ∈ parts active, (∃ i ∈ t, jac t = g i) ∨
    Nonempty (Minor k (t.sum g) (jac t) dx)

def multiplicity (k q : ℕ) := k * 2^k * q

theorem local_extension (v : LocalData k) (q h : ℕ)
    (hram : v.active.Nonempty → v.divisorial → 2 ≤ v.index)
    (hjac : ∀ t ∈ parts v.active, v.jac t ≤ q * t.sum v.bad)
    (hvan : ∀ i ∈ v.active, multiplicity k q * v.bad i ≤ h) :
    v.active.sum v.g ≤ h + 2*v.dx := by
  have hdx : v.active.Nonempty → 1 ≤ v.dx := by
    intro hne
    by_cases hd : v.divisorial
    · have := v.different hd
      have := hram hne hd
      omega
    obtain ⟨r,hk,hi⟩ := v.rank hd
    omega
  apply (cancel v.active v.g v.jac v.dx hdx v.generators).trans
  apply Nat.add_le_add_right
  by_cases he : v.active.Nonempty
  · obtain ⟨i,hi,heq⟩ := exists_mem_eq_sup v.active he v.bad
    apply (prescribed_vanishing_order_sum_bound v.active v.bad v.jac
      (by simpa using card_le_univ v.active) (fun j hj => le_sup (f := v.bad) hj) hjac).trans
    rw [heq]
    exact hvan i hi
  have he' : parts v.active = ∅ := by
    ext t
    simp [part_mem,not_nonempty_iff_eq_empty.mp he]
  simp [he']

end RDS.Moving
