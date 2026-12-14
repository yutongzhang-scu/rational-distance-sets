import RationalDistance.CurveClosure
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Order.Zorn

/-! Noetherian induction on the ideal of equations of an arbitrary point set,
and maximal enlargement inside a fixed locus. -/
noncomputable section
open Set
namespace RDS
variable {K : Type} [Field K] {d : ℕ}

def equations (S : Set (Vec K d)) : Ideal (Poly K d) where
  carrier := {p | Vanishes S p}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro p q hp hq x hx
    rw [map_add,hp x hx,hq x hx,zero_add]
  smul_mem' := by
    intro p q hq x hx
    rw [smul_eq_mul,map_mul,hq x hx,mul_zero]

lemma equations_anti {S T : Set (Vec K d)} (h : S ⊆ T) : equations T ≤ equations S :=
  fun _ hp x hx => hp x (h hx)

theorem prime_induction (P : Set (Vec K d) → Prop)
    (hfin : ∀ S, S.Finite → P S)
    (hprime : ∀ S, S.Infinite → PrimeEquations S → P S)
    (hjoin : ∀ S T, P S → P T → P (S ∪ T)) (S : Set (Vec K d)) : P S := by
  classical
  by_contra h
  obtain ⟨A,ha,hmax⟩ := exists_maximalFor_of_wellFoundedGT (fun T => ¬ P T)
    equations ⟨S,h⟩
  have hi : A.Infinite := fun hf => ha (hfin A hf)
  apply ha
  apply hprime A hi
  constructor
  · obtain ⟨x,hx⟩ := hi.nonempty
    intro h1
    simpa using h1 x hx
  intro p q hpq
  by_contra! hbad
  have cut (f : Poly K d) (hf : ¬Vanishes A f) :
      P {x ∈ A | MvPolynomial.eval x f = 0} := by
    by_contra hh
    exact hf (hmax hh (equations_anti fun _ hx => hx.1) (show f ∈ equations
      {x ∈ A | MvPolynomial.eval x f = 0} from fun _ hx => hx.2))
  apply ha
  have he : A = {x ∈ A | MvPolynomial.eval x p = 0} ∪
      {x ∈ A | MvPolynomial.eval x q = 0} := by
    ext x
    constructor
    · intro hx
      have he := hpq x hx
      rw [map_mul,mul_eq_zero] at he
      exact he.imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
    exact fun hx => hx.elim And.left And.left
  exact he.symm ▸ hjoin _ _ (cut p hbad.1) (cut q hbad.2)

def Cross (G : Gram K d) (S T : Set (Vec K d)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, ∃ z, quad G (x-y) = z^2

lemma cross_symm {G : Gram K d} {S T : Set (Vec K d)}
    (h : Cross G S T) : Cross G T S := by
  intro y hy x hx
  rw [quad_swap]
  exact h x hx y hy

theorem maximal_inside {G : Gram K d} {S V : Set (Vec K d)}
    (hc : Compatible G S) (hs : S ⊆ V) :
    ∃ M, S ⊆ M ∧ M ⊆ V ∧ Compatible G M ∧
      ∀ x ∈ V, (∀ y ∈ M, ∃ z, quad G (x-y) = z^2) → x ∈ M := by
  let P := {T : Set (Vec K d) | T ⊆ V ∧ Compatible G T}
  have hu (c : Set (Set (Vec K d))) (h : c ⊆ P) (hh : IsChain (· ⊆ ·) c)
      (_ : c.Nonempty) : ∃ u ∈ P, ∀ t ∈ c, t ⊆ u := by
    refine ⟨⋃₀ c,⟨sUnion_subset fun t ht => (h ht).1,?_⟩,fun _ ht => subset_sUnion_of_mem ht⟩
    rintro x ⟨a,ha,hx⟩ y ⟨b,hb,hy⟩
    obtain ⟨t,ht,hat,hbt⟩ := hh.directedOn _ ha _ hb
    exact (h ht).2 (hat hx) (hbt hy)
  obtain ⟨M,hsm,⟨hm,hcM⟩,hmax⟩ := zorn_subset_nonempty P hu S ⟨hs,hc⟩
  refine ⟨M,hsm,hm,hcM,fun x hx h => ?_⟩
  have hi : insert x M ∈ P := by
    refine ⟨insert_subset hx hm,?_⟩
    intro u hu v hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact ⟨0,by simp [quad]⟩
    · exact h _ hv
    · rw [quad_swap]
      exact h _ hu
    exact hcM hu hv
  exact hmax hi (subset_insert _ _) (mem_insert _ _)

theorem finite_presentation {X : Type} {E : Set X} (he : E.Finite) :
    ∃ (e : ℕ) (a : Fin e → X), range a = E := by
  letI := he.fintype
  let f := (Fintype.equivFin E).symm
  exact ⟨_,fun i => (f i).val,Set.ext fun x =>
    ⟨by rintro ⟨i,rfl⟩; exact (f i).property,fun hx =>
      ⟨f.symm ⟨x,hx⟩,by simp⟩⟩⟩

/-- Sets described exactly by a finite collection of good charts up to
a finite set. -/
def Presented (S : Set (Vec K d)) : Prop :=
  ∃ (E : Set (Vec K d)) (T : Set (Chart K d)), E.Finite ∧ T.Finite ∧
    (∀ C ∈ T, C.good) ∧ S = E ∪ ⋃ C ∈ T, C.points

theorem Presented.finite {S : Set (Vec K d)} (hs : S.Finite) : Presented S :=
  ⟨S,∅,hs,finite_empty,by simp,by simp⟩

theorem Presented.union {S T : Set (Vec K d)} (hs : Presented S) (ht : Presented T) :
    Presented (S ∪ T) := by
  obtain ⟨E,A,hE,hA,ha,rfl⟩ := hs
  obtain ⟨F,B,hF,hB,hb,rfl⟩ := ht
  refine ⟨E ∪ F,A ∪ B,hE.union hF,hA.union hB,fun C h => h.elim (ha C) (hb C),?_⟩
  ext x
  simp only [mem_union,mem_iUnion]
  grind

theorem Presented.completion {G : Gram K d} {S M : Set (Vec K d)}
    (hp : Presented M) (hs : S ⊆ M) (hc : Compatible G M) : Completion G S := by
  obtain ⟨E,T,hE,hT,hg,rfl⟩ := hp
  obtain ⟨e,a,rfl⟩ := finite_presentation hE
  obtain ⟨t,b,rfl⟩ := finite_presentation hT
  have he : unionOf a b = range a ∪ ⋃ C ∈ range b, C.points := by
    ext x
    simp [unionOf,mem_range]
  exact ⟨e,t,a,b,fun i => hg _ (mem_range_self _),he.symm ▸ hs,he.symm ▸ hc⟩

end RDS
