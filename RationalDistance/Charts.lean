import RationalDistance.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.LinearCombination

/-! §5. Explicit affine charts. On a short Weierstrass curve every rational
function can be written (A(x)+y B(x))/Q(x). We use a common denominator,
and shrink the open by absorbing additional excluded abscissas into Q.
The line uses the equation y = 0. -/

noncomputable section
open Polynomial Set
namespace RDS

structure Chart (K : Type) [CommRing K] (d : ℕ) where
  cubic : Bool
  a : K
  b : K
  den : K[X]
  left : Fin d → K[X]
  right : Fin d → K[X]

namespace Chart
variable {K : Type} [Field K] {d : ℕ} (C : Chart K d)

def smooth : Prop := C.cubic = true → 4 * C.a ^ 3 + 27 * C.b ^ 2 ≠ 0

def source : Set (K × K) :=
  {p | if C.cubic then p.2 ^ 2 = p.1 ^ 3 + C.a * p.1 + C.b else p.2 = 0}

def domain : Set (K × K) := {p | p ∈ C.source ∧ C.den.eval p.1 ≠ 0}

def value (p : K × K) : Vec K d := fun i =>
  ((C.left i).eval p.1 + p.2 * (C.right i).eval p.1) / C.den.eval p.1

def points : Set (Vec K d) := C.value '' C.domain

def varying : Prop := ∃ p ∈ C.domain, ∃ q ∈ C.domain, C.value p ≠ C.value q

def good : Prop := C.smooth ∧ C.varying ∧ C.domain.Infinite

/-- A common degree for the projective forms Q, Aᵢ + Y Bᵢ after homogenizing. -/
def degreeLE (D : ℕ) : Prop :=
  C.den.natDegree ≤ D ∧ ∀ i, (C.left i).natDegree ≤ D ∧ (C.right i).natDegree + 1 ≤ D

lemma degree_exists : ∃ D, C.degreeLE D := by
  refine ⟨C.den.natDegree + Finset.univ.sup (fun i =>
      (C.left i).natDegree + (C.right i).natDegree + 1), Nat.le_add_right _ _, ?_⟩
  intro i
  have h := Finset.le_sup (f := fun k =>
      (C.left k).natDegree + (C.right k).natDegree + 1) (Finset.mem_univ i)
  dsimp at h
  omega

lemma finite_vertical (x : K) : {p ∈ C.source | p.1 = x}.Finite := by
  cases hc : C.cubic with
  | false =>
    apply (finite_singleton (x, (0 : K))).subset
    rintro ⟨u,v⟩ ⟨h,rfl⟩
    simp [source, hc] at h
    simp [h]
  | true =>
    let p : K[X] := X ^ 2 - Polynomial.C (x ^ 3 + C.a * x + C.b)
    have hp : p ≠ 0 := by
      intro h
      have hh := congrArg natDegree (sub_eq_zero.mp h)
      rw [natDegree_C, natDegree_X_pow] at hh
      contradiction
    apply ((finite_setOf_isRoot hp).image fun y => (x,y)).subset
    rintro ⟨u,v⟩ ⟨h,rfl⟩
    refine ⟨v, ?_,rfl⟩
    simp [source, hc] at h
    simpa [IsRoot,p,sub_eq_zero] using h

lemma finite_abscissas {s : Set (K × K)} (hs : s ⊆ C.source)
    (hf : (Prod.fst '' s).Finite) : s.Finite :=
  Set.Finite.of_finite_fibers Prod.fst hf fun x _ =>
    (C.finite_vertical x).subset fun _ h => ⟨hs h.1, h.2⟩

lemma domain_infinite (hs : C.source.Infinite) (hq : C.den ≠ 0) :
    C.domain.Infinite := by
  have hfin : {p ∈ C.source | C.den.eval p.1 = 0}.Finite := by
    apply C.finite_abscissas (fun _ h => h.1)
    exact (finite_setOf_isRoot hq).subset (by rintro _ ⟨p,h,rfl⟩; exact h.2)
  exact (hs.diff hfin).mono fun p h => ⟨h.1,fun hz => h.2 ⟨h.1,hz⟩⟩

def rhs : K[X] := X ^ 3 + Polynomial.C C.a * X + Polynomial.C C.b

lemma rhs_degree : C.rhs.natDegree = 3 := by
  have h : (X ^ 3 + Polynomial.C C.a * X : K[X]).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
  unfold rhs
  rw [natDegree_add_eq_left_of_natDegree_lt, h]
  simp [h]

/-- The cubic has odd degree, so it cannot be a square in K(X). -/
lemma norm_nonzero (A B : K[X]) (h : A ≠ 0 ∨ B ≠ 0) :
    A ^ 2 - C.rhs * B ^ 2 ≠ 0 := by
  intro he
  have hr : C.rhs ≠ 0 := by
    intro hz
    have hd := C.rhs_degree
    simp [hz] at hd
  have heq := sub_eq_zero.mp he
  by_cases hb : B = 0
  · simp [hb] at heq
    exact h.elim (fun ha => ha heq) (fun hn => hn hb)
  have hd := congrArg natDegree heq
  rw [natDegree_mul hr (pow_ne_zero _ hb), natDegree_pow, natDegree_pow, C.rhs_degree] at hd
  omega

/-- Nonconstancy, witnessed on two rational points, implies every fiber is finite. -/
theorem finite_fiber (hv : C.varying) (z : Vec K d) :
    (C.domain ∩ C.value ⁻¹' {z}).Finite := by
  obtain ⟨p,hp,q,hq,hne⟩ := hv
  obtain ⟨r,hr,hrz⟩ : ∃ r ∈ C.domain, C.value r ≠ z := by
    by_cases hh : C.value p = z
    · exact ⟨q,hq,fun he => hne (hh.trans he.symm)⟩
    exact ⟨p,hp,hh⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hrz
  let A := C.left i - Polynomial.C (z i) * C.den
  let B := C.right i
  have hor : A.eval r.1 + r.2 * B.eval r.1 ≠ 0 := by
    intro he
    apply hi
    change (_ + _) / _ = _
    rw [div_eq_iff hr.2]
    simp only [A,B,eval_sub,eval_C,eval_mul] at he
    linear_combination he
  have he (s : K × K) (hs : s ∈ C.domain ∩ C.value ⁻¹' {z}) :
      A.eval s.1 + s.2 * B.eval s.1 = 0 := by
    have h := congrFun (show C.value s = z from hs.2) i
    simp only [value,div_eq_iff hs.1.2] at h
    simp only [A,B,eval_sub,eval_C,eval_mul]
    linear_combination h
  apply C.finite_abscissas fun _ h => h.1.1
  cases hc : C.cubic with
  | false =>
    have ha : A ≠ 0 := by
      have hr0 : r.2 = 0 := by simpa [source,hc] using hr.1
      intro hh
      simp [hh,hr0] at hor
    apply (finite_setOf_isRoot ha).subset
    rintro _ ⟨s,hs,rfl⟩
    have hs0 : s.2 = 0 := by simpa [source,hc] using hs.1.1
    simpa [IsRoot,hs0] using he s hs
  | true =>
    have hab : A ≠ 0 ∨ B ≠ 0 := by
      by_contra! h
      simp [h.1,h.2] at hor
    apply (finite_setOf_isRoot (C.norm_nonzero A B hab)).subset
    rintro _ ⟨s,hs,rfl⟩
    have hs' : s.2^2 = C.rhs.eval s.1 := by simpa [source,hc,rhs] using hs.1.1
    change eval _ _ = 0
    rw [eval_sub, eval_mul, eval_pow, eval_pow, ← hs', eq_neg_of_add_eq_zero_left (he s hs)]
    ring

theorem infinite_points (h : C.good) : C.points.Infinite := by
  intro hf
  exact h.2.2 (Set.Finite.of_finite_fibers C.value hf fun z _ => C.finite_fiber h.2.1 z)

end Chart
end RDS
