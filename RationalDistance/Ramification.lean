import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic

/-! # Arithmetic consequences of odd branch orders

This module formalizes the elementary arithmetic step in the proof of
Proposition 4.2. The valuation identity for a morphism of curves, the
construction of the relevant covers, and Riemann--Hurwitz are geometric
inputs and are not asserted here. Once those data are supplied, the parity,
ramification-contribution, and genus calculations below are checked by Lean.
-/

namespace RDS

/-- Odd order downstairs and a square after pullback force even ramification
index. The equation is the valuation identity `e * ord(f) = 2 * ord(sqrt f)`.
-/
theorem even_ramification_of_odd_order
    {e m r : ℕ} (hval : e * m = 2 * r) (hm : Odd m) : Even e := by
  have heven : Even (e * m) := by
    rw [hval]
    exact ⟨r, by ring⟩
  rw [Nat.even_mul] at heven
  rcases heven with he | hmEven
  · exact he
  · exact False.elim ((Nat.not_even_iff_odd.mpr hm) hmEven)

/-- A finite fiber of total degree `2k`, with all local degrees `2r` and
`r ≥ 1`, contributes at least `k` to the ramification divisor. This is the
finite-sum inequality used for each odd-order branch value. -/
theorem ramification_sum_ge_half_degree
    {α : Type*} (s : Finset α) (r : α → ℕ) (k : ℕ)
    (hdegree : 2 * s.sum r = 2 * k)
    (hpositive : ∀ x ∈ s, 1 ≤ r x) :
    k ≤ s.sum (fun x => 2 * r x - 1) := by
  have hsum : s.sum r = k := by omega
  rw [← hsum]
  apply Finset.sum_le_sum
  intro x hx
  have hxpos := hpositive x hx
  omega

/-- The previous estimate stated directly in terms of the local degrees in a
finite fiber. The total degree is the sum of the local degrees, and every
local degree is assumed even and positive. -/
theorem ramification_sum_ge_half_degree_of_even_fiber
    {α : Type*} (s : Finset α) (e : α → ℕ) (degree : ℕ)
    (htotal : s.sum e = degree)
    (heven : ∀ x ∈ s, Even (e x))
    (hpositive : ∀ x ∈ s, 0 < e x) :
    degree / 2 ≤ s.sum (fun x => e x - 1) := by
  classical
  let half : α → ℕ := fun x => e x / 2
  have hlocal (x : α) (hx : x ∈ s) : e x = 2 * half x := by
    dsimp [half]
    exact (Nat.two_mul_div_two_of_even (heven x hx)).symm
  have hdegree : degree = 2 * s.sum half := by
    calc
      degree = s.sum e := htotal.symm
      _ = s.sum (fun x => 2 * half x) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hlocal x hx
      _ = 2 * s.sum half := by rw [Finset.mul_sum]
  have hhalf : degree / 2 = s.sum half := by
    rw [hdegree]
    simp
  rw [hhalf]
  calc
    s.sum half ≤ s.sum (fun x => 2 * half x - 1) :=
      ramification_sum_ge_half_degree s half (s.sum half) (by simp) (by
        intro x hx
        have he := hlocal x hx
        have hp := hpositive x hx
        omega)
    _ = s.sum (fun x => e x - 1) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← hlocal x hx]

/-- Combine the valuation identity for a square pullback with the fiberwise
ramification estimate. If every downstairs order is odd and the pulled-back
function is a square, then each local ramification index is even and the
fiber contributes at least half the covering degree. -/
theorem ramification_sum_ge_half_degree_of_square_pullback
    {α : Type*} (s : Finset α) (e m r : α → ℕ) (degree : ℕ)
    (htotal : s.sum e = degree)
    (hvaluation : ∀ x ∈ s, e x * m x = 2 * r x)
    (hodd : ∀ x ∈ s, Odd (m x))
    (hpositive : ∀ x ∈ s, 0 < e x) :
    degree / 2 ≤ s.sum (fun x => e x - 1) := by
  have heven : ∀ x ∈ s, Even (e x) := by
    intro x hx
    exact even_ramification_of_odd_order (hvaluation x hx) (hodd x hx)
  exact ramification_sum_ge_half_degree_of_even_fiber
    s e degree htotal heven hpositive

/-- If every local degree in a finite fiber is positive and even, then the
fiber has at most half as many geometric points as the covering degree. -/
theorem even_fiber_card_le_half_degree
    {α : Type*} (s : Finset α) (e : α → ℕ) (degree : ℕ)
    (htotal : s.sum e = degree)
    (heven : ∀ x ∈ s, Even (e x))
    (hpositive : ∀ x ∈ s, 0 < e x) :
    s.card ≤ degree / 2 := by
  have hcard : s.card * 2 = s.sum (fun _ : α => 2) := by simp
  have hsum : s.sum (fun _ : α => 2) ≤ s.sum e := by
    apply Finset.sum_le_sum
    intro x hx
    have he := heven x hx
    have hp := hpositive x hx
    rcases he with ⟨k, hk⟩
    omega
  have hdegree : s.card * 2 ≤ degree := by
    calc
      s.card * 2 = s.sum (fun _ : α => 2) := hcard
      _ ≤ s.sum e := hsum
      _ = degree := htotal
  omega

/-- Contributions from finitely many distinct branch values add. -/
theorem total_ramification_ge_card_mul
    {α : Type*} (branchValues : Finset α) (k : ℕ) (contribution : α → ℕ)
    (heach : ∀ b ∈ branchValues, k ≤ contribution b) :
    branchValues.card * k ≤ branchValues.sum contribution := by
  calc
    branchValues.card * k = branchValues.sum (fun _ => k) := by simp
    _ ≤ branchValues.sum contribution := by
      apply Finset.sum_le_sum
      intro b hb
      exact heach b hb

/-- Numeric form of the Riemann--Hurwitz contradiction in Proposition 4.2.
`k` is half the degree. Each of more than four branch fibers contributes at
least `k`, and the base curve has genus zero or one. The displayed
Riemann--Hurwitz inequality then forces the covering curve to have genus at
least two. -/
theorem genus_ge_two_of_many_branch_fibers
    {g h k m R : ℕ}
    (hk : 0 < k)
    (hm : 4 < m)
    (hcontrib : m * k ≤ R)
    (hRH : ((2 * g : ℕ) : ℤ) - 2 ≥
      (2 * k : ℕ) * (((2 * h : ℕ) : ℤ) - 2) + R) :
    2 ≤ g := by
  let T : ℤ := (2 * (k : ℤ)) * ((2 * (h : ℤ)) - 2)
  have hprod : 5 * k ≤ m * k := Nat.mul_le_mul_right k (by omega)
  have hbaseTerm : -(4 * (k : ℤ)) ≤ T := by
    have hdegree_nonneg : (0 : ℤ) ≤ 2 * (k : ℤ) := by positivity
    have hgenus_nonneg : (0 : ℤ) ≤ 2 * (h : ℤ) := by positivity
    have hmul : (0 : ℤ) ≤ (2 * (k : ℤ)) * (2 * (h : ℤ)) :=
      mul_nonneg hdegree_nonneg hgenus_nonneg
    calc
      -(4 * (k : ℤ)) ≤ (2 * (k : ℤ)) * (2 * (h : ℤ)) - 4 * (k : ℤ) := by omega
      _ = T := by dsimp [T]; ring
  have hmR : (5 * (k : ℤ)) ≤ (R : ℤ) := by
    have hmR' : 5 * k ≤ R := le_trans hprod hcontrib
    exact_mod_cast hmR'
  have hRH' : ((2 * g : ℕ) : ℤ) - 2 ≥ T + R := by
    dsimp [T]
    exact hRH
  have hterm :
      T + (R : ℤ) > 0 := by
    have hkpos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
    have hsum := add_le_add hbaseTerm hmR
    have hsumLower : (k : ℤ) ≤ T + (R : ℤ) := by
      calc
        (k : ℤ) = -(4 * (k : ℤ)) + 5 * (k : ℤ) := by ring
        _ ≤ T + (R : ℤ) := hsum
    exact lt_of_lt_of_le hkpos hsumLower
  have hleft : ((2 * g : ℕ) : ℤ) - 2 > 0 := lt_of_lt_of_le hterm hRH'
  omega

/-- The contrapositive form used in Proposition 4.2. For a cover of a curve
of genus at most one, branch values whose fibers each contribute at least
half the covering degree number at most four, provided the
Riemann--Hurwitz inequality holds. The geometric construction of the cover,
the identification of its ramification divisor, and Riemann--Hurwitz itself
remain hypotheses at the call site. -/
theorem branch_values_le_four_of_genus_le_one
    {α : Type*} (branchValues : Finset α) {g h k R : ℕ}
    (hk : 0 < k) (hg : g ≤ 1) (hh : h ≤ 1)
    (contribution : α → ℕ)
    (heach : ∀ b ∈ branchValues, k ≤ contribution b)
    (hbranch : branchValues.sum contribution ≤ R)
    (hRH : ((2 * g : ℕ) : ℤ) - 2 ≥
      (2 * k : ℕ) * (((2 * h : ℕ) : ℤ) - 2) + R) :
    branchValues.card ≤ 4 := by
  by_contra hlarge
  have hmany : 4 < branchValues.card := by omega
  have hbranchTotal := total_ramification_ge_card_mul branchValues k contribution heach
  have htotal : branchValues.card * k ≤ R := le_trans hbranchTotal hbranch
  have hhcases : h = 0 ∨ h = 1 := by omega
  rcases hhcases with hh | hh
  · subst h
    have hgenus := genus_ge_two_of_many_branch_fibers hk hmany htotal hRH
    omega
  · subst h
    have hgenus := genus_ge_two_of_many_branch_fibers hk hmany htotal hRH
    omega

/-- End-to-end arithmetic form of the final argument in Proposition 4.2.
For each selected branch value, an odd valuation downstairs and a square
after pullback force even local degrees. Each such fiber then contributes at
least half the even covering degree. The Riemann--Hurwitz inequality rules
out more than four values when both genera are at most one. The existence of
these finite fibers and the geometric Riemann--Hurwitz data are inputs. -/
theorem branch_values_le_four_of_square_pullback
    {α β : Type*} (branchValues : Finset β) (fiber : β → Finset α)
    {g h k R : ℕ} (hk : 0 < k) (hg : g ≤ 1) (hh : h ≤ 1)
    (e m r : β → α → ℕ)
    (hdegree : ∀ b ∈ branchValues, (fiber b).sum (e b) = 2 * k)
    (hvaluation : ∀ b ∈ branchValues, ∀ x ∈ fiber b,
      e b x * m b x = 2 * r b x)
    (hodd : ∀ b ∈ branchValues, ∀ x ∈ fiber b, Odd (m b x))
    (hpositive : ∀ b ∈ branchValues, ∀ x ∈ fiber b, 0 < e b x)
    (hbranch : branchValues.sum
      (fun b => (fiber b).sum (fun x => e b x - 1)) ≤ R)
    (hRH : ((2 * g : ℕ) : ℤ) - 2 ≥
      (2 * k : ℕ) * (((2 * h : ℕ) : ℤ) - 2) + R) :
    branchValues.card ≤ 4 := by
  apply branch_values_le_four_of_genus_le_one
    branchValues hk hg hh (fun b => (fiber b).sum (fun x => e b x - 1))
    ?_ hbranch hRH
  intro b hb
  have hcontrib := ramification_sum_ge_half_degree_of_square_pullback
    (fiber b) (e b) (m b) (r b) (2 * k) (hdegree b hb)
    (fun x hx => hvaluation b hb x hx)
    (fun x hx => hodd b hb x hx)
    (fun x hx => hpositive b hb x hx)
  simpa using hcontrib

/-- The valuation estimate for the product of Jacobian ideals in the proof of
Proposition 2.1. There are at most `2^k` nonempty subsets of the `k` local
branch divisors. If each subset ideal has valuation at most `q` times the sum
of the valuations of its constituent bad loci, then the total is at most
`k * 2^k * q * H`, where `H` is a common upper bound for the individual
valuations. The geometric containment of ideal powers in the Jacobian ideals
is recorded in `hlocal` and remains an input.
-/
theorem prescribed_vanishing_order_sum_bound
    {k q H : ℕ} (active : Finset (Fin k)) (badOrder : Fin k → ℕ)
    (jacobianOrder : Finset (Fin k) → ℕ)
    (hactive : active.card ≤ k)
    (hbad : ∀ i ∈ active, badOrder i ≤ H)
    (hlocal : ∀ s ∈ (active.powerset.filter Finset.Nonempty),
        jacobianOrder s ≤ q * s.sum badOrder) :
    (active.powerset.filter Finset.Nonempty).sum jacobianOrder ≤
        k * 2 ^ k * q * H := by
  classical
  let subsets : Finset (Finset (Fin k)) :=
    active.powerset.filter Finset.Nonempty
  have hsubsets : subsets.card ≤ 2 ^ k := by
    dsimp [subsets]
    calc
      (active.powerset.filter Finset.Nonempty).card ≤ active.powerset.card := by
            exact Finset.card_filter_le _ _
      _ = 2 ^ active.card := by simp
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hactive
  have hsum_bad (s : Finset (Fin k))
      (hs : s ∈ active.powerset) :
      s.sum badOrder ≤ k * H := by
    have hsum := Finset.sum_le_card_nsmul s badOrder H (fun i hi =>
      hbad i ((Finset.mem_powerset.mp hs) hi))
    have hcard : s.card ≤ k := by
      calc
        s.card ≤ active.card := Finset.card_le_card (Finset.mem_powerset.mp hs)
        _ ≤ k := hactive
    simpa only [nsmul_eq_mul] using hsum.trans (Nat.mul_le_mul_right H hcard)
  have hlocal' (s : Finset (Fin k)) (hs : s ∈ subsets) :
      jacobianOrder s ≤ q * (k * H) := by
    have hs' : s ∈ active.powerset :=
      (Finset.mem_filter.mp hs).1
    calc
      jacobianOrder s ≤ q * s.sum badOrder := hlocal s hs
      _ ≤ q * (k * H) := Nat.mul_le_mul_left q (hsum_bad s hs')
  have hsum := Finset.sum_le_card_nsmul subsets jacobianOrder (q * (k * H)) hlocal'
  calc
    subsets.sum jacobianOrder ≤ subsets.card * (q * (k * H)) := by
      simpa only [nsmul_eq_mul] using hsum
    _ ≤ 2 ^ k * (q * (k * H)) := Nat.mul_le_mul_right _ hsubsets
    _ = k * 2 ^ k * q * H := by ring

/-- Add an abstract genus-to-finiteness implication for a point set to the
preceding square-pullback argument. The hypotheses do not identify a curve or
instantiate Faltings' theorem. -/
theorem branch_values_le_four_of_square_pullback_of_infinite_point_finiteness
    {α β : Type*} (rationalPoints : Set α)
    (branchValues : Finset β) (fiber : β → Finset α)
    {g h k R : ℕ} (hk : 0 < k) (hh : h ≤ 1)
    (hpoints : rationalPoints.Infinite)
    (hFaltings : 2 ≤ g → rationalPoints.Finite)
    (e m r : β → α → ℕ)
    (hdegree : ∀ b ∈ branchValues, (fiber b).sum (e b) = 2 * k)
    (hvaluation : ∀ b ∈ branchValues, ∀ x ∈ fiber b,
      e b x * m b x = 2 * r b x)
    (hodd : ∀ b ∈ branchValues, ∀ x ∈ fiber b, Odd (m b x))
    (hpositive : ∀ b ∈ branchValues, ∀ x ∈ fiber b, 0 < e b x)
    (hbranch : branchValues.sum
      (fun b => (fiber b).sum (fun x => e b x - 1)) ≤ R)
    (hRH : ((2 * g : ℕ) : ℤ) - 2 ≥
      (2 * k : ℕ) * (((2 * h : ℕ) : ℤ) - 2) + R) :
    branchValues.card ≤ 4 := by
  have hg : g ≤ 1 := by
    by_contra hnot
    have hgenus : 2 ≤ g := by omega
    exact hpoints (hFaltings hgenus)
  exact branch_values_le_four_of_square_pullback
    branchValues fiber hk hg hh e m r hdegree hvaluation hodd hpositive hbranch hRH

end RDS
