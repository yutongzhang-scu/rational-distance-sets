import RationalDistance.RationalClosure

/-! Descending the equations of an arbitrary affine variety along a
finite tuple of coefficients. The source, base and projection are over ℚ. -/
noncomputable section
namespace RDS.Ultra
open MvPolynomial Set
variable {K : Type} [Field K] [CharZero K] {b d : ℕ}

def substParams (a : Vec K b) (d : ℕ) : Poly ℚ (b+d) →+* Poly K d :=
  eval₂Hom (C.comp (algebraMap ℚ K)) (Fin.append (C ∘ a) X)

theorem substParams_eval (a : Vec K b) (P : Poly ℚ (b+d)) (x : Vec K d) :
    eval x (substParams a d P) = eval₂ (algebraMap ℚ K) (Fin.append a x) P := by
  have he : (eval x).comp (substParams a d) = eval₂Hom (algebraMap ℚ K) (Fin.append a x) := by
    ext i
    · simp [substParams]
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [substParams,-Fin.natAdd_eq_addNat]
  exact DFunLike.congr_fun he P

theorem in_spec_range (a : Vec K b) (P : Poly K d) (h : (P.coeffs : Set K) ⊆ range a) :
    P ∈ range (substParams a d) := by
  let u := eval₂Hom (algebraMap ℚ K) a
  have hc : (P.coeffs : Set K) ⊆ range u := by
    intro x hx
    obtain ⟨i,rfl⟩ := h hx
    exact ⟨X i,eval₂Hom_X' _ _ _⟩
  obtain ⟨q,rfl⟩ := mem_range_map_iff_coeffs_subset.mpr hc
  clear h hc
  induction q using MvPolynomial.induction_on with
  | C c =>
    refine ⟨rename (Fin.castAdd d) c,?_⟩
    rw [map_C]
    induction c using MvPolynomial.induction_on with
    | C t => simp [substParams,u]
    | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
    | mul_X p i hp =>
      rw [map_mul,map_mul,hp,map_mul,map_mul,rename_X]
      simp [substParams,u]
  | add p q hp hq =>
    obtain ⟨x,hx⟩ := hp
    obtain ⟨y,hy⟩ := hq
    exact ⟨x+y,by rw [map_add,hx,hy,map_add]⟩
  | mul_X p i hp =>
    obtain ⟨x,hx⟩ := hp
    refine ⟨x * X (Fin.natAdd b i),?_⟩
    rw [map_mul,hx,map_mul,map_X]
    simp [substParams,-Fin.natAdd_eq_addNat]

/-- Every ideal is extended from its contraction over finitely many
coefficients. Relations among the coefficients remain in the contraction. -/
theorem finite_parameters (I : Ideal (Poly K d)) :
    ∃ b : ℕ, ∃ a : Vec K b, Ideal.map (substParams a d) (Ideal.comap (substParams a d) I) = I := by
  classical
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian I
  let t := s.biUnion (fun P => P.coeffs)
  let e := (Fintype.equivFin t).symm
  let a := fun i => (e i).val
  refine ⟨_,a,le_antisymm (Ideal.map_comap_le) ?_⟩
  conv_lhs => rw [← hs]
  apply Submodule.span_le.mpr
  intro P hp
  obtain ⟨Q,hQ⟩ := in_spec_range a P (by
    intro c hc
    let z : t := ⟨c,Finset.mem_biUnion.mpr ⟨P,hp,hc⟩⟩
    exact ⟨e.symm z,congrArg Subtype.val (e.apply_symm_apply z)⟩)
  rw [← hQ]
  apply Ideal.mem_map_of_mem
  change substParams a d Q ∈ I
  rw [hQ,← hs]
  exact Submodule.subset_span hp

def familyIdeal (a : Vec K b) (I : Ideal (Poly K d)) :=
  Ideal.comap (substParams a d) I

def parameterIdeal (a : Vec K b) : Ideal (Poly ℚ b) := RingHom.ker (eval₂Hom (algebraMap ℚ K) a)

theorem parameter_equations (a : Vec K b) :
    parameterIdeal a = rationalIdeal {a} := by
  ext p
  rw [rational_mem]
  simp only [Set.mem_singleton_iff,forall_eq]
  rfl

theorem parameter_integral (a : Vec F b) : Canonical.GeomPrime (parameterIdeal a) := by
  rw [parameter_equations]
  apply geometric_rational
  exact ⟨by simp [Vanishes],by simp [Vanishes]⟩

theorem base_of_family (a : Vec K b) (I : Ideal (Poly K d)) (h : I.IsPrime) :
    Ideal.comap (rename (Fin.castAdd d) : Poly ℚ b →ₐ[ℚ] Poly ℚ (b+d)).toRingHom
      (familyIdeal a I) = parameterIdeal a := by
  ext P
  change substParams a d (rename (Fin.castAdd d) P) ∈ I ↔ eval₂ (algebraMap ℚ K) a P = 0
  have he : substParams a d (rename (Fin.castAdd d) P) =
      C (eval₂ (algebraMap ℚ K) a P) := by
    induction P using MvPolynomial.induction_on with
    | C t => simp [substParams]
    | add p q hp hq => rw [map_add,map_add,hp,hq,eval₂_add,map_add]
    | mul_X p i hp => rw [map_mul,map_mul,hp,eval₂_mul,map_mul,rename_X];simp [substParams]
  rw [he]
  constructor
  · intro hz
    by_contra hn
    have hu := I.mul_mem_left (C (eval₂ (algebraMap ℚ K) a P)⁻¹) hz
    rw [← map_mul,inv_mul_cancel₀ hn,map_one] at hu
    exact h.one_notMem hu
  intro hz
  rw [hz,map_zero]
  exact I.zero_mem

end RDS.Ultra
