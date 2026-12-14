import RationalDistance.Charts
namespace RDS.Chart
open Set Polynomial
variable {K : Type} [Field K] {d : ℕ}

theorem shrink (T : Chart K d) (hv : T.varying) (hs : T.smooth)
    {Z : Set (Vec K d)} (hz : Z.Finite) :
    ∃ U : Chart K d, U.smooth ∧ U.points ⊆ T.points \ Z ∧ (T.points \ U.points).Finite := by
  classical
  let B := T.domain ∩ T.value ⁻¹' Z
  have hb : B.Finite := by
    apply Set.Finite.of_finite_fibers T.value
    · exact hz.subset (by rintro _ ⟨x,hx,rfl⟩; exact hx.2)
    intro z _
    exact (T.finite_fiber hv z).subset fun x hx => ⟨hx.1.1,hx.2⟩
  let s := (hb.image Prod.fst).toFinset
  let q : K[X] := ∏ t ∈ s, (X - C t)
  have hq (x : K) : q.eval x ≠ 0 ↔ x ∉ Prod.fst '' B := by
    simp [q,eval_prod,Finset.prod_eq_zero_iff,s,sub_eq_zero]
  let U : Chart K d := { T with den := T.den*q, left := fun i => T.left i*q, right := fun i => T.right i*q }
  have hd (p : K × K) : p ∈ U.domain ↔ p ∈ T.domain ∧ p.1 ∉ Prod.fst '' B := by
    simp [domain,U,source,eval_mul,hq,and_assoc]
  have he (p : K × K) (hp : p.1 ∉ Prod.fst '' B) : U.value p = T.value p := by
    funext i
    simp only [value,U,eval_mul,← mul_assoc,← add_mul]
    exact mul_div_mul_right _ _ ((hq _).mpr hp)
  refine ⟨U,hs,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨hm,hn⟩ := (hd p).mp hp
    rw [he p hn]
    exact ⟨⟨p,hm,rfl⟩,fun h => hn ⟨p,⟨hm,h⟩,rfl⟩⟩
  let E := {p ∈ T.domain | p.1 ∈ Prod.fst '' B}
  have hf : E.Finite := T.finite_abscissas (fun _ h => h.1.1)
    ((hb.image Prod.fst).subset (by rintro _ ⟨p,hp,rfl⟩; exact hp.2))
  apply (hf.image T.value).subset
  rintro _ ⟨⟨p,hp,rfl⟩,hn⟩
  refine ⟨p,⟨hp,?_⟩,rfl⟩
  by_contra h
  exact hn ⟨p,(hd p).mpr ⟨hp,h⟩,he p h⟩
theorem shrink_ramified (T : Chart K d) (hv : T.varying) (hs : T.smooth) :
    ∃ U : Chart K d, U.smooth ∧ (T.points \ U.points).Finite ∧
      ∀ x ∈ U.points, ∃ p ∈ T.domain, T.value p = x ∧ (T.cubic = true → p.2 ≠ 0) := by
  let Z := {p ∈ T.domain | T.cubic = true ∧ p.2 = 0}
  have hz : Z.Finite := by
    apply T.finite_abscissas (fun _ h => h.1.1)
    have hn : T.rhs ≠ 0 := by
      intro h
      have hd := T.rhs_degree
      simp [h] at hd
    apply (finite_setOf_isRoot hn).subset
    rintro _ ⟨p,⟨hp,hc,he⟩,rfl⟩
    have e := hp.1
    simp [source,hc,he] at e
    simpa [IsRoot,rhs] using e.symm
  obtain ⟨U,hu,hi,hf⟩ := T.shrink hv hs (hz.image T.value)
  refine ⟨U,hu,hf,?_⟩
  intro x hx
  obtain ⟨⟨p,hp,he⟩,hn⟩ := hi hx
  exact ⟨p,hp,he,fun hc h => hn ⟨p,⟨hp,hc,h⟩,he⟩⟩

end RDS.Chart
