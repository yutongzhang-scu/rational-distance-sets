import RationalDistance.Transfer
/-! Density in every finite product, after an arbitrary field extension.
We use separate polynomiality, so coefficients may depend on all other blocks. -/
noncomputable section
namespace RDS
open Set MvPolynomial
variable {K L : Type} [Field K] [Field L] {d r : ℕ}

/-- The geometric zero set of all base equations. -/
def geometric (f : K →+* L) (S : Set (Vec K d)) : Set (Vec L d) :=
  {x | ∀ P, Vanishes S P → eval₂ f x P = 0}

lemma geometric_mem (f : K →+* L) {S : Set (Vec K d)} {x : Vec K d} (hx : x ∈ S) :
    f ∘ x ∈ geometric f S := by
  intro P hp
  rw [← eval₂_comp, hp x hx, map_zero]

lemma density [Algebra K L] {S : Set (Vec K d)} (P : Poly L d)
    (h : ∀ x ∈ S, eval (algebraMap K L ∘ x) P = 0) {y : Vec L d}
    (hy : y ∈ geometric (algebraMap K L) S) : eval y P = 0 := by
  have rep : ∃ (n : ℕ) (b : Fin n → L) (q : Fin n → Poly K d),
      LinearIndependent K b ∧ ∀ z : Vec L d,
        eval z P = ∑ i, eval₂ (algebraMap K L) z (q i) * b i := by
    let B := Module.Free.chooseBasis K L
    let I := Module.Free.ChooseBasisIndex K L
    have aux (p : Poly L d) : ∃ q : I →₀ Poly K d, ∀ z : Vec L d,
        eval z p = q.sum fun i a => eval₂ (algebraMap K L) z a * B i := by
      induction p using MvPolynomial.induction_on with
      | C c =>
        refine ⟨(B.repr c).mapRange C (map_zero _),fun z => ?_⟩
        rw [eval_C, Finsupp.sum_mapRange_index (by simp)]
        simpa [Finsupp.linearCombination_apply,Algebra.smul_def] using (B.linearCombination_repr c).symm
      | add a b ha hb =>
        obtain ⟨u,hu⟩ := ha
        obtain ⟨v,hv⟩ := hb
        refine ⟨u+v,fun z => ?_⟩
        rw [map_add,hu,hv,Finsupp.sum_add_index' (by simp) (by simp [add_mul])]
      | mul_X a j ha =>
        obtain ⟨u,hu⟩ := ha
        refine ⟨u.mapRange (fun p => p * X j) (zero_mul _),fun z => ?_⟩
        rw [map_mul,hu,eval_X,Finsupp.sum_mapRange_index (by simp)]
        simp only [Finsupp.sum,Finset.sum_mul,eval₂_mul,eval₂_X]
        exact Finset.sum_congr rfl fun i _ => by ring
    obtain ⟨u,hu⟩ := aux P
    let e := (Fintype.equivFin u.support).symm
    let a := fun i => (e i).val
    refine ⟨_,fun i => B (a i),fun i => u (a i),
      B.linearIndependent.comp a (Subtype.val_injective.comp e.injective),fun z => ?_⟩
    rw [hu, Finsupp.sum, ← Finset.sum_attach]
    exact (Equiv.sum_comp e (fun i => eval₂ (algebraMap K L) z (u i.val) * B i.val)).symm
  obtain ⟨n,b,q,hi,he⟩ := rep
  have hz (i : Fin n) : Vanishes S (q i) := by
    intro x hx
    apply Fintype.linearIndependent_iff.mp hi (fun j => eval x (q j)) _ i
    simpa [Algebra.smul_def,eval₂_comp] using (he _).symm.trans (h x hx)
  rw [he]
  exact Finset.sum_eq_zero fun i _ => by rw [hy _ (hz i),zero_mul]


def Separate (p : (Fin r → Vec L d) → L) : Prop :=
  ∀ (x : Fin r → Vec L d) (i : Fin r), ∃ q : Poly L d,
    ∀ z, p (Function.update x i z) = eval z q

theorem product_density (f : K →+* L) {S : Set (Vec K d)}
    {p : (Fin r → Vec L d) → L} (hp : Separate p)
    (h : ∀ a : Fin r → S, p (fun i => f ∘ (a i).val) = 0)
    (y : Fin r → Vec L d) (hy : ∀ i, y i ∈ geometric f S) : p y = 0 := by
  classical
  letI := f.toAlgebra
  have aux (s : Finset (Fin r)) (x : Fin r → Vec L d)
      (hx : ∀ i, x i ∈ geometric f S)
      (hx' : ∀ i ∉ s, ∃ a : S, x i = f ∘ a.val) : p x = 0 := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      choose a ha using fun i => hx' i (by simp)
      exact (congrArg p (funext ha)).trans (h a)
    | @insert i s hi ih =>
      obtain ⟨q,hq⟩ := hp x i
      have hz : ∀ a ∈ S, eval (algebraMap K L ∘ a) q = 0 := by
        intro a ha
        rw [← hq]
        apply ih
        · intro j
          by_cases he : j = i
          · subst j
            rw [Function.update_self]
            exact geometric_mem f ha
          rw [Function.update_of_ne he]
          exact hx j
        intro j hj
        by_cases he : j = i
        · subst j
          exact ⟨⟨a,ha⟩,Function.update_self _ _ _⟩
        rw [Function.update_of_ne he]
        exact hx' j (by simp [he,hj])
      have hh := (hq (x i)).trans (density q hz (hx i))
      simpa using hh
  exact aux Finset.univ y hy (by simp)

theorem hit_open (f : K →+* L) {S : Set (Vec K d)}
    {p : (Fin r → Vec L d) → L} (hp : Separate p)
    (y : Fin r → Vec L d) (hy : ∀ i, y i ∈ geometric f S) (hn : p y ≠ 0) :
    ∃ a : Fin r → S, p (fun i => f ∘ (a i).val) ≠ 0 := by
  by_contra! h
  exact hn (product_density f hp h y hy)

end RDS

