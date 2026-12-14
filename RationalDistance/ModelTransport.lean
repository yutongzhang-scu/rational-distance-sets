import RationalDistance.ComplexEmbedding

/-! Extension of constants for rational ideals, for affine projections
and for the dominant component of each fibered power. -/
noncomputable section
namespace RDS.Ultra
open Set MvPolynomial Canonical
variable {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L] {n b d r : ℕ}
    (e : K →+* L)

theorem rational_transport (Z : Set (Vec K n)) :
    rationalIdeal ((fun z => e ∘ z) '' Z) = rationalIdeal Z := by
  ext P
  simp only [rational_mem,Set.forall_mem_image]
  have eq : algebraMap ℚ L = e.comp (algebraMap ℚ K) := Subsingleton.elim _ _
  simp only [eq,← eval₂_comp_left,map_eq_zero_iff _ e.injective]

theorem parameter_transport (a : Vec K b) : parameterIdeal (e ∘ a) = parameterIdeal a := by
  rw [parameter_equations,parameter_equations,← rational_transport e {a},Set.image_singleton]

theorem subst_transport (a : Vec K b) (d : ℕ) :
    substParams (e ∘ a) d = (MvPolynomial.map e).comp (substParams a d) := by
  ext i
  · change _ = _
    have h : algebraMap ℚ L = e.comp (algebraMap ℚ K) := Subsingleton.elim _ _
    simp [substParams,h]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [substParams,-Fin.natAdd_eq_addNat]

def ModelOverQ.transport {a : Vec K b} {I : Ideal (Poly K d)} (M : ModelOverQ a I) :
    ModelOverQ (e ∘ a) (Ideal.map (MvPolynomial.map e) I) where
  J := M.J
  prime := M.prime
  integral := M.integral
  base := by rw [parameter_transport]; exact M.base
  projection := by rw [parameter_transport]; exact M.projection
  generic := by rw [subst_transport,← Ideal.map_map,M.generic]

omit [CharZero K] [CharZero L] in
theorem cylinder_image (a : Vec K b) (S : Set (Vec K d)) (r : ℕ) :
    cylinder (e ∘ a) ((fun x => e ∘ x) '' S) r =
      (fun z => e ∘ z) '' cylinder a S r := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    choose y hy he using hx
    have hh : x = fun j => e ∘ y j := funext fun j => (he j).symm
    exact ⟨_,⟨y,hy,rfl⟩,by rw [hh,pack_map]⟩
  rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨fun i => e ∘ x i,fun i => mem_image_of_mem _ (hx i),(pack_map _ _ _).symm⟩

theorem horizontal_transport (a : Vec K b) (S : Set (Vec K d)) (r : ℕ) :
    Horizontal (e ∘ a) (Ideal.map (MvPolynomial.map e) (equations S)) r
      (rationalIdeal (cylinder a S r)) := by
  have h := horizontal_cylinder (e ∘ a) ((fun x => e ∘ x) '' S) r
  rw [cylinder_image,rational_transport,← equations_map] at h
  exact h

omit [CharZero K] [CharZero L] in
theorem transfer_gt (bc : GroundChange K) (I : Ideal (Poly K d))
    (hp : GeomPrime I) (h : gt K d I) : gt L d (Ideal.map (MvPolynomial.map e) I) := by
  letI := hp L e
  refine ⟨hp L e,(bc _ I h.choose hp L _ ?_).mpr h⟩
  exact ⟨e,hp L e,⟨AlgEquiv.refl⟩⟩

end RDS.Ultra
