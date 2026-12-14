import RationalDistance.QuadraticPrime

/-! Arbitrary families of polynomials that are pointwise squares on a
dense set of a curve. An elementary abelian automorphism bound on the
smooth model forces the tower to terminate. -/
noncomputable section
open Set MvPolynomial
namespace RDS
variable {K : Type} [Field K] {d n r : ℕ} {S : Set (Vec K d)}

def CurveSet (S : Set (Vec K d)) : Prop :=
  S.Infinite ∧ PrimeEquations S ∧ AlgebraicDimensionLEOne S

def project (f : Fin d → Fin n) (z : Vec K n) : Vec K d := z ∘ f

def SignBound (K : Type) [Field K] : Prop :=
  ∀ (d : ℕ) (S : Set (Vec K d)), CurveSet S → ∀ r, SignFamily S r → r ≤ 8

structure Tower (S : Set (Vec K d)) (n r : ℕ) where
  top : Set (Vec K n)
  curve : CurveSet top
  idx : Fin d → Fin n
  onto : project idx '' top = S
  e : Fin r → Fin n → Bool
  preserve : ∀ i, ∀ z ∈ top, signMove (e i) z ∈ top
  over : ∀ i, ∀ z ∈ top, project idx (signMove (e i) z) = project idx z
  distinct : ∀ i j, i ≠ j → ∃ z ∈ top, signMove (e i) z ≠ signMove (e j) z

namespace Tower
def initial (h : CurveSet S) : Tower S d 1 where
  top := S
  curve := h
  idx := id
  onto := by simp [project]
  e := fun _ _ => false
  preserve := fun _ _ hz => hz
  over := fun _ _ _ => rfl
  distinct := fun i j hne => (hne (Subsingleton.elim i j)).elim

variable (t : Tower S n r)
def pull (P : Poly K d) : Poly K n := rename t.idx P

lemma eval_pull (P : Poly K d) (z : Vec K n) :
    eval z (t.pull P) = eval (project t.idx z) P := eval_rename _ _ _

lemma split_pull {P : Poly K d} (h : SplitOn S P) : SplitOn t.top (t.pull P) := by
  intro z hz
  rw [eval_pull]
  exact h _ (t.onto.subset (mem_image_of_mem (project t.idx) hz))

lemma inv_pull (P : Poly K d) (i : Fin r) : Invariant t.top (t.pull P) (t.e i) := by
  intro z hz
  rw [eval_pull,eval_pull,t.over i z hz]

def step [CharZero K] (P : Poly K d) (h : SplitOn S P) (hn : ¬GenericSquare t.top (t.pull P)) :
    Tower S (n+1) (r*2) := by
  let A := adj t.top (t.pull P)
  have hs := t.split_pull h
  have ht : drop '' A = t.top := drop_adj hs
  have hp := prime_adj t.curve.2.1 hs hn
  have hi : A.Infinite := fun hf => t.curve.1 (ht ▸ hf.image drop)
  let f : Fin (r*2) ≃ Fin r × Bool :=
    (Fintype.equivFinOfCardEq (α := Fin r × Bool) (by simp)).symm
  let j : Fin d → Fin (n+1) := fun k => (t.idx k).castSucc
  refine ⟨A,⟨hi,hp,dimension_adj t.curve.2.2 Subset.rfl hp⟩,j,?_,
    fun i => addSign (t.e (f i).1) (f i).2,
    fun i => extend_sign (t.preserve _) (t.inv_pull _ _) _,?_,?_⟩
  · change (project t.idx ∘ drop) '' A = S
    exact (image_image (project t.idx) drop A).symm.trans ((congrArg (fun U => project t.idx '' U) ht).trans t.onto)
  · intro i z hz
    change project t.idx (drop (signMove (addSign (t.e (f i).1) (f i).2) z)) = project t.idx (drop z)
    rw [drop_sign]
    exact t.over _ _ hz.1
  · exact fun i k hik => distinct_sign t.e t.curve.2.1 hs hn t.distinct _ _ (f.injective.ne hik)

end Tower

theorem simultaneous_squares [CharZero K] (hb : SignBound K)
    (h : CurveSet S) (F : Set (Poly K d)) (hf : ∀ P ∈ F, SplitOn S P) :
    ∃ (n r : ℕ) (t : Tower S n r), ∀ P ∈ F, GenericSquare t.top (t.pull P) := by
  classical
  by_contra! hbad
  have ht (k : ℕ) : ∃ n, Nonempty (Tower S n (2^k)) := by
    induction k with
    | zero => exact ⟨d,⟨Tower.initial h⟩⟩
    | succ k ih =>
      obtain ⟨n,⟨t⟩⟩ := ih
      obtain ⟨P,hP,hn⟩ := hbad n _ t
      rw [pow_succ]
      exact ⟨n+1,⟨t.step P (hf P hP) hn⟩⟩
  obtain ⟨n,⟨t⟩⟩ := ht 4
  have hle := hb n t.top t.curve _ ⟨t.e,t.preserve,t.distinct⟩
  norm_num at hle

end RDS
