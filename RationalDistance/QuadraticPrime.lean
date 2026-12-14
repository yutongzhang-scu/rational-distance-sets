import RationalDistance.QuadraticStep

/-! The norm of a polynomial reduced modulo Z²-P. -/
noncomputable section
open Set MvPolynomial
namespace RDS
variable {K : Type} [Field K] {d : ℕ} {S : Set (Vec K d)} {P : Poly K d}

theorem reduce_adj (P : Poly K d) (F : Poly K (d+1)) :
    ∃ A B : Poly K d, ∀ z ∈ adj S P,
      eval z F = eval (drop z) A + z (Fin.last d) * eval (drop z) B := by
  induction F using MvPolynomial.induction_on with
  | C a => exact ⟨C a,0,by simp⟩
  | add p q h k =>
    obtain ⟨a,b,ha⟩ := h
    obtain ⟨c,e,hc⟩ := k
    refine ⟨a+c,b+e,fun z hz => ?_⟩
    rw [map_add,ha z hz,hc z hz,map_add,map_add]
    ring
  | mul_X p i h =>
    obtain ⟨a,b,ha⟩ := h
    cases i using Fin.lastCases with
    | last =>
      refine ⟨P*b,a,fun z hz => ?_⟩
      rw [map_mul,eval_X,ha z hz,map_mul,hz.2]
      ring
    | cast j =>
      refine ⟨a*X j,b*X j,fun z hz => ?_⟩
      rw [map_mul,ha z hz,eval_X,map_mul,map_mul,eval_X]
      unfold drop
      ring

theorem norm_adj (F : Poly K (d+1)) (hn : ¬ GenericSquare S P)
    (hf : ¬ Vanishes (adj S P) F) :
    ∃ N : Poly K d, ¬ Vanishes S N ∧
      ∀ z ∈ adj S P, eval z F = 0 → eval (drop z) N = 0 := by
  obtain ⟨a,b,h⟩ := reduce_adj (S := S) P F
  refine ⟨a^2 - P*b^2,?_,?_⟩
  · intro hv
    by_cases hb : Vanishes S b
    · apply hf
      intro z hz
      have he := hv (drop z) hz.1
      rw [map_sub,map_pow,map_mul,map_pow,hb _ hz.1] at he
      have ha : eval (drop z) a = 0 := by simpa using he
      rw [h z hz,ha,hb _ hz.1,mul_zero,add_zero]
    exact hn ⟨a,b,hb,hv⟩
  intro z hz he
  rw [h z hz] at he
  rw [map_sub,map_pow,map_mul,map_pow,hz.2,eq_neg_of_add_eq_zero_left he]
  ring

theorem prime_adj (hp : PrimeEquations S) (hs : SplitOn S P)
    (hn : ¬ GenericSquare S P) : PrimeEquations (adj S P) := by
  have hsur : ∀ x ∈ S, ∃ z ∈ adj S P, drop z = x := by
    intro x hx
    exact (show x ∈ drop '' adj S P by rw [drop_adj hs]; exact hx)
  constructor
  · intro h
    apply hp.1
    intro x hx
    obtain ⟨z,hz,rfl⟩ := hsur x hx
    simpa using h z hz
  intro F G h
  by_contra! hb
  obtain ⟨A,hA,hf⟩ := norm_adj F hn hb.1
  obtain ⟨B,hB,hg⟩ := norm_adj G hn hb.2
  apply (hp.2 A B ?_).elim hA hB
  intro x hx
  obtain ⟨z,hz,rfl⟩ := hsur x hx
  have he := h z hz
  rw [map_mul,mul_eq_zero] at he ⊢
  exact he.imp (hf z hz) (hg z hz)

def signMove (e : Fin d → Bool) (x : Vec K d) : Vec K d :=
  fun i => if e i then - x i else x i

def SignFamily (S : Set (Vec K d)) (r : ℕ) : Prop :=
  ∃ e : Fin r → Fin d → Bool,
    (∀ i, ∀ x ∈ S, signMove (e i) x ∈ S) ∧
    (∀ i j, i ≠ j → ∃ x ∈ S, signMove (e i) x ≠ signMove (e j) x)

def Invariant (S : Set (Vec K d)) (P : Poly K d) (e : Fin d → Bool) :=
  ∀ x ∈ S, eval (signMove e x) P = eval x P

def addSign (e : Fin d → Bool) (b : Bool) : Fin (d+1) → Bool := Fin.snoc e b

@[simp] lemma drop_sign (e : Fin d → Bool) (b : Bool) (z : Vec K (d+1)) :
    drop (signMove (addSign e b) z) = signMove e (drop z) := by
  ext i
  simp [drop,signMove,addSign]

@[simp] lemma last_sign (e : Fin d → Bool) (b : Bool) (z : Vec K (d+1)) :
    signMove (addSign e b) z (Fin.last d) =
    if b then -z (Fin.last d) else z (Fin.last d) := by
  simp [signMove,addSign]

theorem extend_sign {e : Fin d → Bool} (h : ∀ x ∈ S, signMove e x ∈ S)
    (he : Invariant S P e) (b : Bool) :
    ∀ z ∈ adj S P, signMove (addSign e b) z ∈ adj S P := by
  intro z hz
  constructor
  · rw [drop_sign]
    exact h _ hz.1
  rw [last_sign,drop_sign,he _ hz.1,hz.2]
  cases b <;> simp

theorem distinct_sign [CharZero K] {r : ℕ} (e : Fin r → Fin d → Bool)
    (hp : PrimeEquations S) (hs : SplitOn S P) (hn : ¬ GenericSquare S P)
    (hd : ∀ i j, i ≠ j → ∃ x ∈ S, signMove (e i) x ≠ signMove (e j) x)
    (i j : Fin r × Bool) (hne : i ≠ j) :
    ∃ z ∈ adj S P, signMove (addSign (e i.1) i.2) z ≠
      signMove (addSign (e j.1) j.2) z := by
  by_cases h : i.1 = j.1
  · have hb : i.2 ≠ j.2 := fun h' => hne (Prod.ext h h')
    have hv : ¬ Vanishes S P := fun hv => hn (generic_zero hp hv)
    unfold Vanishes at hv
    push_neg at hv
    obtain ⟨x,hx,h0⟩ := hv
    obtain ⟨t,ht⟩ := hs x hx
    have ht0 : t ≠ 0 := by intro he; simp [he] at ht; contradiction
    refine ⟨joinLast x t,by simp [adj,hx,ht],fun he => ?_⟩
    have hl := congrFun he (Fin.last d)
    rw [last_sign,last_sign,last_join] at hl
    cases hi : i.2 <;> cases hj : j.2 <;> simp [hi,hj] at hb hl
    · exact ht0 (by linear_combination hl / 2)
    · exact ht0 (by linear_combination -hl / 2)
  obtain ⟨x,hx,hh⟩ := hd _ _ h
  obtain ⟨t,ht⟩ := hs x hx
  refine ⟨joinLast x t,by simp [adj,hx,ht],fun he => hh ?_⟩
  simpa only [drop_sign,drop_join] using congrArg drop he

end RDS
