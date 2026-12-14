import RationalDistance.EllipticAut
import Mathlib.Algebra.MvPolynomial.Polynomial

/-! Finiteness of the zero locus of a nonzero regular function on
an integral affine curve, from the bivariate dependence definition. -/
noncomputable section
namespace RDS
open Set MvPolynomial
variable {K : Type} [Field K] {d : ℕ} {S : Set (Vec K d)}

private theorem remove_X {A : Type} [CommRing A] [IsDomain A] (q : Polynomial A) (hq : q ≠ 0) :
    ∃ (n : ℕ) (p : Polynomial A), q = Polynomial.X ^ n * p ∧ Polynomial.eval 0 p ≠ 0 := by
  by_cases h : Polynomial.eval 0 q = 0
  · obtain ⟨p,hp⟩ := Polynomial.X_dvd_iff.mpr ((Polynomial.coeff_zero_eq_eval_zero q).trans h)
    have hn := right_ne_zero_of_mul (hp ▸ hq : Polynomial.X * p ≠ 0)
    have hd : p.natDegree < q.natDegree := by rw [hp,Polynomial.natDegree_X_mul hn];omega
    obtain ⟨n,t,he,ht⟩ := remove_X p hn
    exact ⟨n+1,t,by rw [hp,he,pow_succ',mul_assoc],ht⟩
  exact ⟨0,q,by simp,h⟩
termination_by q.natDegree

private theorem finite_one_variable (P : Poly K 1) (hn : P ≠ 0) :
    {a : K | eval (fun _ => a) P = 0}.Finite := by
  let e : Fin 1 ≃ PUnit.{1} := Equiv.ofUnique _ _
  let f := (renameEquiv K e).trans (pUnitAlgEquiv K)
  have h : f P ≠ 0 := (map_ne_zero_iff _ f.injective).mpr hn
  apply (Polynomial.finite_setOf_isRoot h).subset
  intro a ha
  change Polynomial.eval₂ (RingHom.id K) a (pUnitAlgEquiv K (rename e P)) = 0
  rw [eval₂_const_pUnitAlgEquiv]
  change eval (fun _ => a) (rename e P) = 0
  rw [eval_rename]
  exact ha

private theorem special_zero {P : Poly K 2}
    (h : P ≠ 0) : ∃ n : ℕ, ∃ Q : Poly K 2, P = X 0 ^ n * Q ∧
      {a : K | eval (fun i : Fin 2 => if i.val = 0 then 0 else a) Q = 0}.Finite := by
  let f := finSuccEquiv K 1
  obtain ⟨n,t,he,ht⟩ := remove_X (f P) ((map_ne_zero_iff _ f.injective).mpr h)
  refine ⟨n,f.symm t,?_,?_⟩
  · apply f.injective
    rw [he,map_mul,map_pow,AlgEquiv.apply_symm_apply,finSuccEquiv_X_zero]
  apply (finite_one_variable _ ht).subset
  intro a ha
  have eq : (Fin.cases (eval (fun _ : Fin 1 => a) (0 : Poly K 1)) (fun _ => a) : Fin 2 → K) =
      (fun i : Fin 2 => if i.val = 0 then 0 else a) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  have hh := eval_polynomial_eval_finSuccEquiv (x := fun _ => a) (f.symm t) (0 : Poly K 1)
  rw [eq,show finSuccEquiv K 1 (f.symm t) = t from f.apply_symm_apply t] at hh
  exact hh.trans ha

theorem CurveSet.finite_zero (hs : CurveSet S) (P : Poly K d) (hp : ¬Vanishes S P) :
    {x ∈ S | eval x P = 0}.Finite := by
  let Z := {x ∈ S | eval x P = 0}
  have hc (i : Fin d) : ((fun x : Vec K d => x i) '' Z).Finite := by
    obtain ⟨R,hR,h⟩ := hs.2.2 P (X i)
    obtain ⟨n,Q,eq,hq⟩ := special_zero hR
    let v := fun x : Vec K d => fun j : Fin 2 =>
      if j.val = 0 then eval x P else eval x (X i)
    let φ := bind₁ (fun j : Fin 2 => if j.val = 0 then P else X i)
    have ev (x : Vec K d) (u : Poly K 2) : eval x (φ u) = eval (v x) u := by
      induction u using MvPolynomial.induction_on with
      | C c => simp [φ]
      | add u w hu hw => rw [map_add,map_add,hu,hw,map_add]
      | mul_X u j hu => simp [φ,v] at *; split <;> simp [hu]
    have hR' : Vanishes S (P^n * φ Q) := by
      intro x hx
      have hh := h x hx
      rw [eq,map_mul,map_pow,eval_X] at hh
      rw [map_mul,map_pow,ev]
      exact hh
    have hn : ¬Vanishes S (P^n) := by
      intro hh
      apply hp
      intro x hx
      have hz := hh x hx
      rw [map_pow] at hz
      exact (not_not.mp fun hne => pow_ne_zero n hne hz)
    have hQ := (hs.2.1.2 _ _ hR').resolve_left hn
    apply hq.subset
    rintro _ ⟨x,hx,rfl⟩
    have hz := hQ x hx.1
    rw [ev] at hz
    simp only [v,hx.2,eval_X] at hz
    exact hz
  exact (Set.Finite.pi' hc).subset (fun x hx i => ⟨x,hx,rfl⟩)

end RDS
