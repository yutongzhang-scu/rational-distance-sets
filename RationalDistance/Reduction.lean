import RationalDistance.Charts
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

/-! Polynomial reduction on a line or short Weierstrass cubic.
The weights of X,Y are 2,3. The equation reduces Y² to a polynomial of
weight at most 6, without increasing the weight. -/
noncomputable section
open Polynomial Set
namespace RDS.Chart
variable {K : Type} [Field K] {d : ℕ} {C : Chart K d}
variable {u v w k m D : ℕ} {A B : K[X]}

/-- Bound on the weight of P(X) times a factor of weight k. -/
def wt (P : K[X]) (k w : ℕ) : Prop := P = 0 ∨ 2 * P.natDegree + k ≤ w

lemma wt.add (a : wt A k w) (b : wt B k w) : wt (A + B) k w := by
  rcases a with rfl | ha
  · simpa using b
  rcases b with rfl | hb
  · simpa [wt] using Or.inr (a := A = 0) ha
  right
  have := natDegree_add_le A B
  omega

lemma wt.mul {k' : ℕ} (a : wt A k u) (b : wt B k' v) :
    wt (A * B) (k + k') (u + v) := by
  rcases a with rfl | ha
  · exact Or.inl (zero_mul _)
  rcases b with rfl | hb
  · exact Or.inl (mul_zero _)
  right
  have h := natDegree_mul_le (p := A) (q := B)
  omega

lemma wt.relax (a : wt A k u) (h : u ≤ w) : wt A k w :=
  a.imp_right fun he => he.trans h

def relation (C : Chart K d) : K[X] := if C.cubic then C.rhs else 0

lemma relation_eq (p : C.domain) : p.val.2 ^ 2 = C.relation.eval p.val.1 := by
  have hp := p.property.1
  cases h : C.cubic
  · simp [source,h] at hp
    simp [relation,h,hp]
  · simpa [relation,rhs,h,source] using hp

lemma wt.reduce (a : wt A 6 w) : wt (C.relation * A) 0 w := by
  have h : C.relation.natDegree ≤ 3 := by
    unfold relation
    split <;> simp [rhs_degree]
  rcases a with rfl | ha
  · exact Or.inl (mul_zero _)
  right
  have := natDegree_mul_le (p := C.relation) (q := A)
  omega

/-- A function on the affine open represented by A(X)+YB(X). -/
def Rep (C : Chart K d) (w : ℕ) (f : C.domain → K) : Prop :=
  ∃ A B : K[X], wt A 0 w ∧ wt B 3 w ∧
    ∀ p : C.domain, f p = A.eval p.val.1 + p.val.2 * B.eval p.val.1

namespace Rep
variable {f g : C.domain → K}

theorem mono (h : Rep C u f) (hle : u ≤ v) : Rep C v f := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  exact ⟨a,b,ha.relax hle,hb.relax hle,e⟩

theorem const (C : Chart K d) (z : K) (w : ℕ) : Rep C w (fun _ => z) :=
  ⟨Polynomial.C z, 0, Or.inr (by simp), Or.inl rfl, by simp⟩

lemma add (a : Rep C w f) (b : Rep C w g) : Rep C w (fun p => f p + g p) := by
  obtain ⟨A,B,hA,hB,h⟩ := a
  obtain ⟨D,E,hD,hE,h'⟩ := b
  refine ⟨A+D,B+E,hA.add hD,hB.add hE,fun p => ?_⟩
  simp only [h,h',eval_add]
  ring

lemma sum {ι : Type} (s : Finset ι) (F : ι → C.domain → K)
    (h : ∀ i ∈ s, Rep C w (F i)) : Rep C w (fun p => ∑ i ∈ s, F i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const C 0 w
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma mul (a : Rep C u f) (b : Rep C v g) : Rep C (u + v) (fun p => f p * g p) := by
  obtain ⟨A,B,hA,hB,h⟩ := a
  obtain ⟨D,E,hD,hE,h'⟩ := b
  refine ⟨A*D+C.relation*(B*E),A*E+B*D,(hA.mul hD).add (hB.mul hE).reduce,
    (hA.mul hE).add (hB.mul hD),fun p => ?_⟩
  simp only [h,h',eval_add,eval_mul,← relation_eq p]
  ring

lemma pow (a : Rep C w f) (k : ℕ) : Rep C (k*w) (fun p => f p ^ k) := by
  induction k with
  | zero => simpa using const C 1 0
  | succ k ih =>
    simp only [pow_succ,Nat.succ_mul]
    exact ih.mul a

lemma prod {ι : Type} (s : Finset ι) (F : ι → C.domain → K) (u : ι → ℕ)
    (h : ∀ i ∈ s, Rep C (u i) (F i)) :
    Rep C (∑ i ∈ s, u i) (fun p => ∏ i ∈ s, F i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const C 1 0
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Rep

def scale (C : Chart K d) (p : C.domain) : K := C.den.eval p.val.1

lemma scale_ne (p : C.domain) : C.scale p ≠ 0 := p.property.2

lemma rep_scale (hd : C.degreeLE D) : Rep C (3*D) C.scale := by
  exact ⟨C.den,0,Or.inr (by have := hd.1; omega),Or.inl rfl,by simp [scale]⟩

lemma rep_coordinate (hd : C.degreeLE D) (i : Fin d) :
    Rep C (3*D) (fun p => C.scale p * C.value p.val i) := by
  obtain ⟨ha,hb⟩ := hd.2 i
  refine ⟨C.left i,C.right i,Or.inr (by omega),Or.inr (by omega),fun p => ?_⟩
  simp only [scale,value]
  rw [mul_div_cancel₀ _ p.property.2]

/-- Homogenizing a monomial with Q to a common power m. -/
lemma rep_monomial (hd : C.degreeLE D) (s : Finset (Fin d)) (e : Fin d → ℕ)
    (h : ∑ i ∈ s, e i ≤ m) : Rep C (m*(3*D))
      (fun p => C.scale p ^ m * ∏ i ∈ s, C.value p.val i ^ (e i)) := by
  have hprod := Rep.prod s (fun i (p : C.domain) =>
    (C.scale p * C.value p.val i) ^ e i) (fun i => e i * (3*D))
    (fun i _ => (rep_coordinate hd i).pow (e i))
  have hh := ((rep_scale hd).pow (m - ∑ i ∈ s, e i)).mul hprod
  rw [← Finset.sum_mul, ← Nat.add_mul, Nat.sub_add_cancel h] at hh
  simpa only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← mul_assoc, ← pow_add, Nat.sub_add_cancel h] using hh

/-- Uniform weighted bound for every affine polynomial of total degree ≤ m.
This avoids assuming a projective projection formula for the degree estimate. -/
theorem rep_polynomial (hd : C.degreeLE D) (P : MvPolynomial (Fin d) K)
    (hp : P.totalDegree ≤ m) :
    Rep C (m*(3*D)) (fun p => C.scale p ^ m * MvPolynomial.eval (C.value p.val) P) := by
  simp only [MvPolynomial.eval_eq, Finset.mul_sum]
  apply Rep.sum _ (fun e (p : C.domain) => C.scale p ^ m *
    (P.coeff e * ∏ i ∈ e.support, C.value p.val i ^ e i))
  intro e he
  have hm := rep_monomial hd e.support e ((MvPolynomial.le_totalDegree he).trans hp)
  simpa only [zero_add, mul_left_comm] using (Rep.const C (P.coeff e) 0).mul hm

end RDS.Chart
