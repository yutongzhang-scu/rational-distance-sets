import RationalDistance.Statements
import Mathlib.Topology.Algebra.MvPolynomial

/-! Intrinsic degrees of the curves and Euclidean non-density. -/
noncomputable section
namespace RDS
open MvPolynomial Set
variable {n B : ℕ}

/-- Filtered Hilbert characterization of the degree of an integral curve.
For such curves this equals the degree of the projective closure, see
docs/PAPER_COVERAGE.md. Only used when a bound is known to exist. -/
def hilbertDegree (V : Set (Vec ℂ n)) :=
  sInf {b : ℕ | ∀ m, HilbertLE V m (m*b+1)}

variable {V : Set (Vec ℂ n)}

theorem LowGenusCurve.minimal (h : LowGenusCurve V B) :
    LowGenusCurve V (hilbertDegree V) ∧ hilbertDegree V ≤ B := by
  have hb : B ∈ {b : ℕ | ∀ m, HilbertLE V m (m*b+1)} := h.degree
  exact ⟨{h with degree := Nat.sInf_mem ⟨B,hb⟩},Nat.sInf_le hb⟩

theorem LowGenusCurve.degree_positive (h : LowGenusCurve V B) : 0 < B := by
  obtain ⟨x,hx,y,hy,hne⟩ := h.positiveDim.nontrivial
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := not_forall.mp (mt funext hne)
  let p : Fin 2 → Poly ℂ n := ![1, X i]
  have hd : ∀ j, (p j).totalDegree ≤ 1 := by
    intro j
    fin_cases j <;> simp [p]
  have hin : IndependentOn V p := by
    intro c hc
    have he (z) (hz : z ∈ V) : c 0 + c 1 * z i = 0 := by
      simpa [Fin.sum_univ_two,p] using hc z hz
    have ha : c 1 * (x i - y i) = 0 := by
      rw [mul_sub,sub_eq_zero]
      exact add_left_cancel ((he x hx).trans (he y hy).symm)
    have hz := (mul_eq_zero.mp ha).resolve_right (sub_ne_zero.mpr hi)
    intro j
    fin_cases j
    · simpa [hz] using he x hx
    · exact hz
  have hc := h.degree 1 p hd hin
  simp only [Fintype.card_fin,one_mul] at hc
  omega

/-- The intrinsic sum of degrees and the number of curves have the same bound. -/
theorem CurveCover.total_degree (h : CurveCover n B)
    (S : Set (Space n)) (hs : RationalDistances S) :
    ∃ (r : ℕ) (V : Fin r → Set (Vec ℂ n)), r ≤ B ∧
      (∀ i, LowGenusCurve (V i) (hilbertDegree (V i))) ∧
      ∑ i, hilbertDegree (V i) ≤ B ∧
      ∀ x ∈ S, ∃ i, complexify (coord x) ∈ V i := by
  obtain ⟨r,V,b,hV,hb,hc⟩ := h S hs
  have hr : ∑ _i : Fin r, 1 ≤ ∑ i, b i :=
    Finset.sum_le_sum fun i _ => (hV i).degree_positive
  refine ⟨r,V,by simpa using hr.trans hb,fun i => (hV i).minimal.1,?_,hc⟩
  exact (Finset.sum_le_sum (fun i _ => (hV i).minimal.2)).trans hb

/-- A nonzero real bivariate polynomial vanishes on a two-coordinate
projection. This strengthens the Euclidean non-density statement. -/
theorem CurveCover.relation (h : CurveCover n B) (S : Set (Space n))
    (hs : RationalDistances S) (i j : Fin n) :
    ∃ q : Poly ℝ 2, q ≠ 0 ∧ ∀ x ∈ S, eval ![x i, x j] q = 0 := by
  have hd := (dimension_iff_trdeg _).mpr (h.closure_dimension S hs)
  obtain ⟨P,hP,hz⟩ := hd (X i) (X j)
  obtain ⟨r,b,q,hb,hq⟩ := coefficient_blocks (K := ℝ) P
  obtain ⟨l,hl⟩ : ∃ l, q l ≠ 0 := by
    by_contra! hh
    exact hP (by simp [hq,hh])
  refine ⟨q l,hl,fun x hx => ?_⟩
  apply (eval_blocks hb q ![x i,x j]).mp _ l
  rw [← hq]
  have he := hz _ (subset_zar _ (mem_image_of_mem (complexify ∘ coord) hx))
  simp only [eval_X,Function.comp_apply] at he
  have hv : (algebraMap ℝ ℂ) ∘ ![x i,x j] =
      fun a : Fin 2 => if a.val = 0 then complexify (coord x) i else complexify (coord x) j := by
    funext a
    fin_cases a <;> rfl
  rwa [hv]

/-- The Erdős–Ulam non-density consequence, in every ambient dimension
at least two and for the actual Euclidean topology. -/
theorem CurveCover.not_dense (h : CurveCover n B) (hn : 2 ≤ n)
    (S : Set (Space n)) (hs : RationalDistances S) : ¬ Dense S := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  obtain ⟨q,hq,hz⟩ := h.relation S hs i j
  let t : Space n → Vec ℝ 2 := fun x => ![x i,x j]
  have ht : Continuous t := by
    apply continuous_pi
    intro a
    fin_cases a
    · exact PiLp.continuous_apply 2 _ i
    · exact PiLp.continuous_apply 2 _ j
  intro hd
  have he : (fun x => eval (t x) q) = fun _ => (0 : ℝ) :=
    Continuous.ext_on hd ((MvPolynomial.continuous_eval q).comp ht)
      continuous_const (fun x hx => hz x hx)
  apply hq
  apply MvPolynomial.funext
  intro y
  let x : Space n := WithLp.toLp 2 (fun a => if a.val = 0 then y 0 else y 1)
  have ht' : t x = y := by
    funext a
    fin_cases a <;> rfl
  rw [map_zero,← ht']
  exact congrFun he x

end RDS
