import RationalDistance.Pluriform

namespace RDS.Canonical
open MvPolynomial

theorem separate_point (W : Ultra.NumberChart) (hg : target W) (x : Vec W.L W.n) :
    ∃ Q : Poly W.L W.n, Q ∉ W.ideal ∧ eval x Q = 0 := by
  obtain ⟨hp,k,hk,c,_⟩ := hg.2
  by_contra! h
  let B := Poly W.L W.n ⧸ W.ideal
  let F := FractionRing B
  have hb : Function.Surjective (algebraMap W.L B) := by
    intro b
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨eval x p,?_⟩
    change Ideal.Quotient.mk W.ideal (C (eval x p)) = _
    apply Ideal.Quotient.eq.mpr
    by_contra hn
    exact h _ hn (by simp)
  let i : Fin k := ⟨0,hk⟩
  obtain ⟨a,b,_,he⟩ := IsFractionRing.div_surjective (A := B) (c.x i)
  obtain ⟨u,rfl⟩ := hb a
  obtain ⟨v,rfl⟩ := hb b
  rw [← IsScalarTower.algebraMap_apply W.L B F,
      ← IsScalarTower.algebraMap_apply W.L B F, ← map_div₀] at he
  have hh := c.dual i i
  have hz := (c.D i).map_algebraMap (u / v)
  rw [← he,hz,if_pos rfl] at hh
  exact zero_ne_one hh

/-- Affine input after comparison with the geometric strong BL theorem. -/
def StrongChart : Prop :=
  ∀ W : Ultra.NumberChart, target W →
    ∃ P : Poly W.L W.n, P ∉ W.ideal ∧
      ∃ s : Finset (Vec W.L W.n),
        (∀ x, (∀ f ∈ W.eqs, eval x f = 0) → eval x P ≠ 0 → x ∈ s)

theorem weak_of_strong (h : StrongChart) : BombieriLang := by
  classical
  intro W hg
  obtain ⟨P,hP,s,hs⟩ := h W hg
  obtain ⟨hp,_⟩ := hg.2
  have aux (t : Finset (Vec W.L W.n)) (ht : t ⊆ s) :
      ∃ Q : Poly W.L W.n, Q ∉ W.ideal ∧ ∀ x ∈ t, eval x Q = 0 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1,hp.one_notMem,by simp⟩
    | @insert a t _ ih =>
      obtain ⟨R,hr,ha⟩ := separate_point W hg a
      obtain ⟨Q,hQ,hx⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) ht)
      refine ⟨R * Q,hp.mul_notMem hr hQ,?_⟩
      intro x hxt
      rcases Finset.mem_insert.mp hxt with rfl | hm
      · simp [ha]
      · simp [hx x hm]
  obtain ⟨Q,hQ,hx⟩ := aux s (by exact fun _ h => h)
  refine ⟨P * Q,hp.mul_notMem hP hQ,?_⟩
  intro x he
  by_cases hz : eval x P = 0
  · simp [hz]
  · simp [hx x (hs x he hz)]

end RDS.Canonical
