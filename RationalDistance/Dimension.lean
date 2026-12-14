import RationalDistance.Hilbert

/-! A concrete algebraic-dependence consequence of the linear Hilbert bound.
For any two polynomial functions on a line or cubic chart, some nontrivial
finite linear combination of their monomials vanishes on the image. -/
noncomputable section
open Set
namespace RDS

variable {K : Type} [Field K] {d D : ℕ}

/-- A nontrivial rectangular monomial relation between two polynomial
functions on `S`. The coefficients are indexed by `0 ≤ i,j ≤ N`. -/
def MonomialRelationOn (S : Set (Vec K d)) (P Q : Poly K d) : Prop :=
  ∃ N : ℕ, ∃ c : Fin (N + 1) × Fin (N + 1) → K,
    (∃ ij, c ij ≠ 0) ∧
    ∀ x ∈ S, ∑ ij, c ij * MvPolynomial.eval x (P ^ ij.1.val * Q ^ ij.2.val) = 0

/-- A polynomial-function criterion for algebraic dimension at most one.
Every pair of polynomial functions on `S` satisfies a nontrivial relation. -/
def AlgebraicDimensionLEOne (S : Set (Vec K d)) : Prop :=
  ∀ P Q : Poly K d, ∃ R : MvPolynomial (Fin 2) K, R ≠ 0 ∧
    ∀ x ∈ S, MvPolynomial.eval
      (fun i => if i.val = 0 then MvPolynomial.eval x P else MvPolynomial.eval x Q) R = 0

namespace Chart
variable {C : Chart K d}

/-- Linear growth of the Hilbert function forces any two polynomial
functions on the chart image to be algebraically dependent. -/
theorem monomial_relation (hd : C.degreeLE D) (P Q : Poly K d) :
    MonomialRelationOn C.points P Q := by
  let r := P.totalDegree + Q.totalDegree
  let L := 3 * D * r
  let N := L + 2
  let ι := Fin (N + 1) × Fin (N + 1)
  let F : ι → Poly K d := fun ij => P ^ ij.1.val * Q ^ ij.2.val
  have hdeg (ij : ι) : (F ij).totalDegree ≤ N * r := by
    dsimp [F, r]
    calc
      (P ^ ij.1.val * Q ^ ij.2.val).totalDegree
          ≤ (P ^ ij.1.val).totalDegree + (Q ^ ij.2.val).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ ≤ ij.1.val * P.totalDegree + ij.2.val * Q.totalDegree :=
            Nat.add_le_add (MvPolynomial.totalDegree_pow _ _) (MvPolynomial.totalDegree_pow _ _)
      _ ≤ N * P.totalDegree + N * Q.totalDegree := by
            have hi : ij.1.val ≤ N := by omega
            have hj : ij.2.val ≤ N := by omega
            exact Nat.add_le_add
              (Nat.mul_le_mul_right _ hi)
              (Nat.mul_le_mul_right _ hj)
      _ = N * r := by dsimp [r]; ring
  have hcard : Fintype.card ι = (N + 1) * (N + 1) := by
    simp [ι, Fintype.card_prod]
  have hlarge : N * r * (3 * D) + 1 < Fintype.card ι := by
    rw [hcard]
    dsimp [N, L, r]
    nlinarith [sq_nonneg (3 * D * (P.totalDegree + Q.totalDegree) : ℝ)]
  by_contra hno
  have hind : IndependentOn C.points F := by
    intro c hc i
    by_contra hci
    exact hno ⟨N, c, ⟨i, hci⟩, hc⟩
  have hbound := C.hilbert_bound hd (N * r) F hdeg hind
  omega

end Chart

variable {N : ℕ} {S : Set (Vec K d)} {P Q : Poly K d}

/-- Exponent vector encoding the monomial `X₀^i X₁^j`. -/
def bivariateExponent (ij : Fin (N + 1) × Fin (N + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 ij.1.val + Finsupp.single 1 ij.2.val

theorem bivariateExponent_injective :
    Function.Injective (bivariateExponent (N := N)) := by
  intro a b h
  have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f (0 : Fin 2)) h
  have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f (1 : Fin 2)) h
  simp [bivariateExponent] at h0 h1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

private theorem bivariateExponent_prod
    (ij : Fin (N + 1) × Fin (N + 1)) (v : Fin 2 → K) :
    (bivariateExponent ij).prod (fun (n : Fin 2) (e : ℕ) => v n ^ e) =
      v 0 ^ ij.1.val * v 1 ^ ij.2.val := by
  change (Finsupp.single (0 : Fin 2) ij.1.val +
      Finsupp.single (1 : Fin 2) ij.2.val).prod
      (fun (n : Fin 2) (e : ℕ) => v n ^ e) = _
  rw [Finsupp.prod_add_index' (by intro n; simp) (by intro n a b; rw [pow_add])]
  rw [Finsupp.prod_single_index (by simp),
    Finsupp.prod_single_index (by simp)]

/-- A polynomial whose coefficients are the rectangular linear relation. -/
def bivariatePolynomial (c : Fin (N + 1) × Fin (N + 1) → K) :
    MvPolynomial (Fin 2) K :=
  ∑ ij, MvPolynomial.monomial (bivariateExponent ij) (c ij)

theorem bivariatePolynomial_ne_zero {c : Fin (N + 1) × Fin (N + 1) → K}
    {ij : Fin (N + 1) × Fin (N + 1)} (hc : c ij ≠ 0) :
    bivariatePolynomial (N := N) c ≠ 0 := by
  intro h
  have hcoeff := congrArg (MvPolynomial.coeff (bivariateExponent ij)) h
  have hinj : ∀ ab, bivariateExponent ab = bivariateExponent ij ↔ ab = ij :=
    fun ab => (bivariateExponent_injective (N := N)).eq_iff
  simp [bivariatePolynomial, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, hinj] at hcoeff
  exact hc hcoeff

/-- A linear dependence among the grid monomials gives an explicit nonzero
polynomial relation between the two polynomial functions. -/
theorem bivariateRelation_of_monomialRelation
    (h : MonomialRelationOn S P Q) :
    ∃ R : MvPolynomial (Fin 2) K, R ≠ 0 ∧
      ∀ x ∈ S, MvPolynomial.eval
        (fun i => if i.val = 0 then MvPolynomial.eval x P else
          MvPolynomial.eval x Q) R = 0 := by
  obtain ⟨N, c, ⟨ij, hij⟩, hvan⟩ := h
  refine ⟨bivariatePolynomial c, bivariatePolynomial_ne_zero hij, ?_⟩
  intro x hx
  let v : Fin 2 → K := fun i =>
    if i.val = 0 then MvPolynomial.eval x P else MvPolynomial.eval x Q
  calc
    MvPolynomial.eval v (bivariatePolynomial c) =
        ∑ ij : Fin (N + 1) × Fin (N + 1),
          c ij * (MvPolynomial.eval x P) ^ ij.1.val *
            (MvPolynomial.eval x Q) ^ ij.2.val := by
      simp only [bivariatePolynomial, map_sum, MvPolynomial.eval_monomial]
      apply Finset.sum_congr rfl
      intro ij _
      rw [bivariateExponent_prod]
      simp [v]
      ring
    _ = ∑ ij : Fin (N + 1) × Fin (N + 1),
        c ij * MvPolynomial.eval x (P ^ ij.1.val * Q ^ ij.2.val) := by
      apply Finset.sum_congr rfl
      intro ij _
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_pow]
      ring
    _ = 0 := hvan x hx

namespace Chart
variable {C : Chart K d}

/-- Every chart image has polynomial-function dimension at most one. -/
theorem algebraicDimensionLEOne (hd : C.degreeLE D) :
    AlgebraicDimensionLEOne C.points := by
  intro P Q
  exact bivariateRelation_of_monomialRelation (C.monomial_relation hd P Q)

end Chart

namespace AlgebraicDimensionLEOne

/-- Algebraic dependence passes to subsets. -/
theorem mono {S T : Set (Vec K d)} (hT : AlgebraicDimensionLEOne T)
    (hST : S ⊆ T) : AlgebraicDimensionLEOne S := by
  intro P Q
  obtain ⟨R, hR, hvan⟩ := hT P Q
  exact ⟨R, hR, fun x hx => hvan x (hST hx)⟩

/-- The product of the dependence relations on two sets vanishes on their
union. This is the algebraic reason a finite union of curves still has
dimension at most one. -/
theorem union {S T : Set (Vec K d)}
    (hS : AlgebraicDimensionLEOne S) (hT : AlgebraicDimensionLEOne T) :
    AlgebraicDimensionLEOne (S ∪ T) := by
  intro P Q
  obtain ⟨R, hR, hRv⟩ := hS P Q
  obtain ⟨U, hU, hUv⟩ := hT P Q
  refine ⟨R * U, mul_ne_zero hR hU, ?_⟩
  intro x hx
  rw [MvPolynomial.eval_mul]
  rcases hx with hx | hx
  · rw [hRv x hx, zero_mul]
  · rw [hUv x hx, mul_zero]

/-- A singleton has algebraic dimension at most zero, hence at most one. -/
theorem singleton (x : Vec K d) :
    AlgebraicDimensionLEOne ({x} : Set (Vec K d)) := by
  intro P Q
  let a := MvPolynomial.eval x P
  refine ⟨MvPolynomial.X 0 - MvPolynomial.C a, ?_, ?_⟩
  · intro h
    have hzero := congrArg (MvPolynomial.eval (fun _ : Fin 2 => 0)) h
    have hone := congrArg (MvPolynomial.eval
      (fun i : Fin 2 => if i = 0 then 1 else 0)) h
    simp [a] at hzero hone
    exact one_ne_zero (by linear_combination hzero + hone)
  · intro y hy
    have hyx : y = x := Set.mem_singleton_iff.mp hy
    subst y
    simp [a]

/-- Every finite family of sets of algebraic dimension at most one has a
union of algebraic dimension at most one. -/
theorem finset_iUnion {ι : Type} [Fintype ι] (s : Finset ι)
    (T : ι → Set (Vec K d))
    (hT : ∀ i, AlgebraicDimensionLEOne (T i)) :
    AlgebraicDimensionLEOne (⋃ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hempty : (⋃ i ∈ (∅ : Finset ι), T i) = ∅ := by ext x; simp
      rw [hempty]
      intro P Q
      refine ⟨1, one_ne_zero, ?_⟩
      intro x hx
      exact (Set.notMem_empty x hx).elim
  | @insert a s ha ih =>
      have hunion : (⋃ i ∈ insert a s, T i) = T a ∪ ⋃ i ∈ s, T i := by
        ext x
        simp
      rw [hunion]
      exact (hT a).union ih

end AlgebraicDimensionLEOne

end RDS
