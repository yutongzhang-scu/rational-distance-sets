import RationalDistance.Reduction

/-! Bounds for the Hilbert function using restrictions of polynomials.
The affine filtration by total degree corresponds to homogenizing to degree m. -/
noncomputable section
open Polynomial Set
namespace RDS
variable {K : Type} [Field K] {d m w D : ℕ} {ι : Type} [Fintype ι]

abbrev Poly (K : Type) [CommSemiring K] (d : ℕ) := MvPolynomial (Fin d) K

/-- Linear independence in the filtered coordinate ring of a set. -/
def IndependentOn (S : Set (Vec K d)) (P : ι → Poly K d) : Prop :=
  ∀ c : ι → K, (∀ x ∈ S, ∑ i, c i * MvPolynomial.eval x (P i) = 0) → ∀ i, c i = 0

/-- Upper bound H(m) ≤ B on the dimension of polynomial functions of degree ≤ m. -/
def HilbertLE (S : Set (Vec K d)) (m B : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (P : ι → Poly K d), (∀ i, (P i).totalDegree ≤ m) →
    IndependentOn S P → Fintype.card ι ≤ B

namespace Chart
variable {C : Chart K d}

lemma coeff_test {l k : ℕ} (A : ι → K[X]) (hA : ∀ i, wt (A i) k w)
    (hl : w < 2*l + k) (c : ι → K)
    (hc : ∀ j : Fin l, ∑ i, c i * (A i).coeff j = 0) (x : K) :
    ∑ i, c i * (A i).eval x = 0 := by
  have h : ∑ i, Polynomial.C (c i) * A i = 0 := by
    apply Polynomial.ext
    intro n
    rw [finset_sum_coeff, coeff_zero]
    simp only [coeff_C_mul]
    by_cases hn : n < l
    · exact hc ⟨n,hn⟩
    apply Finset.sum_eq_zero
    intro i _
    rcases hA i with he | he
    · simp [he]
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (A i).natDegree < n), mul_zero]
  simpa using congrArg (evalRingHom x) h

/-- The coefficients of reduced representatives give a linear independence test. -/
lemma rep_bound (f : ι → C.domain → K) (hf : ∀ i, Rep C w (f i))
    (hi : ∀ c : ι → K, (∀ p, ∑ i, c i * f i p = 0) → ∀ i, c i = 0) :
    Fintype.card ι ≤ w + 1 := by
  choose A B hA hB he using hf
  let a := w / 2 + 1
  let b := w / 2
  let v : ι → (Fin a → K) × (Fin b → K) :=
    fun i => (fun j => (A i).coeff j, fun j => (B i).coeff j)
  have hv : LinearIndependent K v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have ha : ∀ j : Fin a, ∑ i, c i * (A i).coeff j = 0 := by
      intro j
      simpa [v, Prod.fst_sum] using congrArg (fun z => z.1 j) hc
    have hb : ∀ j : Fin b, ∑ i, c i * (B i).coeff j = 0 := by
      intro j
      simpa [v, Prod.snd_sum] using congrArg (fun z => z.2 j) hc
    apply hi
    intro p
    simp only [he, mul_add, Finset.sum_add_distrib, mul_left_comm (c _) p.val.2,
      ← Finset.mul_sum, coeff_test A hA (by unfold a; omega) c ha,
      coeff_test B hB (by unfold b; omega) c hb, mul_zero, add_zero]
  have h := hv.fintype_card_le_finrank
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin,
    Fintype.card_fin] at h
  unfold a b at h
  omega

theorem hilbert_bound (hd : C.degreeLE D) (m : ℕ) :
    HilbertLE C.points m (m * (3*D) + 1) := by
  intro ι inst P hp hi
  apply rep_bound _ (fun i => rep_polynomial hd (P i) (hp i))
  intro c hc
  apply hi c
  rintro _ ⟨p,hp',rfl⟩
  let q : C.domain := ⟨p,hp'⟩
  apply mul_left_cancel₀ (pow_ne_zero m (scale_ne q))
  rw [mul_zero]
  simpa only [Finset.mul_sum, mul_left_comm (c _) (C.scale q ^ m)] using hc q

/-- A nonzero function of bounded weight has finitely many zeros. -/
lemma Rep.finite_zero {f : C.domain → K} (h : Rep C w f) (hr : ∃ r, f r ≠ 0) :
    {p : C.domain | f p = 0}.Finite := by
  obtain ⟨A,B,_,_,he⟩ := h
  obtain ⟨r,hr⟩ := hr
  rw [he] at hr
  let z : Set (K × K) := Subtype.val '' {p : C.domain | f p = 0}
  have hz : z.Finite := by
    apply C.finite_abscissas (s := z)
    · rintro _ ⟨p,_,rfl⟩
      exact p.property.1
    cases hc : C.cubic with
    | false =>
      have hy (p : C.domain) : p.val.2 = 0 := by simpa [source,hc] using p.property.1
      have ha : A ≠ 0 := by
        intro hA
        simp [hA,hy r] at hr
      have hroot : Prod.fst '' z ⊆ {x | IsRoot A x} := by
        rintro x ⟨y,hyz,rfl⟩
        rcases hyz with ⟨p,hp,rfl⟩
        have hz : A.eval p.val.1 = 0 := by
          simpa [he,hy p] using (show f p = 0 from hp)
        simpa [IsRoot] using hz
      exact (finite_setOf_isRoot ha).subset hroot
    | true =>
      have hab : A ≠ 0 ∨ B ≠ 0 := by
        by_contra! h0
        simp [h0.1,h0.2] at hr
      have hroot : Prod.fst '' z ⊆ {x | IsRoot (A ^ 2 - C.rhs * B ^ 2) x} := by
        rintro x ⟨y,hyz,rfl⟩
        rcases hyz with ⟨p,hp,rfl⟩
        have hy : p.val.2 ^ 2 = C.rhs.eval p.val.1 := by
          simpa [source,hc,rhs] using p.property.1
        have hf : A.eval p.val.1 + p.val.2 * B.eval p.val.1 = 0 := by
          simpa [he] using (show f p = 0 from hp)
        change Polynomial.eval p.val.1 (A ^ 2 - C.rhs * B ^ 2) = 0
        rw [eval_sub,eval_mul,eval_pow,eval_pow,← hy]
        rw [eq_neg_of_add_eq_zero_left hf, neg_sq]
        ring
      exact (finite_setOf_isRoot (C.norm_nonzero A B hab)).subset hroot
  have hi : Set.InjOn Subtype.val {p : C.domain | f p = 0} :=
    Subtype.val_injective.injOn
  apply Set.Finite.of_finite_image hz hi

theorem finite_section (P : Poly K d) (hr : ∃ x ∈ C.points, MvPolynomial.eval x P ≠ 0) :
    {x ∈ C.points | MvPolynomial.eval x P = 0}.Finite := by
  obtain ⟨D,hd⟩ := C.degree_exists
  obtain ⟨_,⟨r,hr,rfl⟩,hne⟩ := hr
  let q : C.domain := ⟨r,hr⟩
  have hf := (rep_polynomial hd P le_rfl).finite_zero
    ⟨q,mul_ne_zero (pow_ne_zero _ (scale_ne q)) hne⟩
  apply (hf.image fun p => C.value p.val).subset
  rintro _ ⟨⟨p,hp,rfl⟩,h⟩
  exact ⟨⟨p,hp⟩,mul_eq_zero_of_right _ h,rfl⟩

end Chart
end RDS
