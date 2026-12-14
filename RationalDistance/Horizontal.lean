import RationalDistance.FiniteParameters

/-! The component of the fibered power dominating the base, determined
by its geometric generic fiber. The defining polynomial identities are
tested over all extensions, so the generic fiber need not be split. -/
noncomputable section
namespace RDS.Ultra
open MvPolynomial Set
variable {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L] {b d r : ℕ}

/-- An embedding of the function field of the base is specified by a
generic tuple a, by using its ideal of relations over ℚ. -/
def Horizontal (a : Vec K b) (I : Ideal (Poly K d)) (r : ℕ)
    (T : Ideal (Poly ℚ (b+r*d))) : Prop :=
  ∀ P, P ∈ T ↔ ∀ (L : Type) [Field L] [CharZero L] (e : K →+* L)
    (y : Fin r → Vec L d), (∀ i, ∀ Q ∈ I, eval₂ e (y i) Q = 0) →
    eval₂ (algebraMap ℚ L) (pack (e ∘ a) y) P = 0

omit [CharZero K] [CharZero L] in
theorem pack_map (e : K →+* L) (a : Vec K b) (x : Fin r → Vec K d) :
    pack (e ∘ a) (fun i => e ∘ x i) = e ∘ pack a x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [pack,-Fin.natAdd_eq_addNat]

theorem horizontal_cylinder (a : Vec K b) (S : Set (Vec K d)) (r : ℕ) :
    Horizontal a (equations S) r (rationalIdeal (cylinder a S r)) := by
  intro P
  rw [rational_mem]
  constructor
  · intro h L _ _ e y hy
    let q := MvPolynomial.map (algebraMap ℚ L) P
    rw [← eval_map]
    apply product_density (S := S) e (pack_poly (e ∘ a) q).separate _ y hy
    intro z
    have hz := h _ ⟨fun i => (z i).val,fun i => (z i).property,rfl⟩
    have hm := congrArg e hz
    rw [eval₂_comp_left,map_zero,show e.comp (algebraMap ℚ K) = algebraMap ℚ L
      from Subsingleton.elim _ _] at hm
    unfold q
    rw [pack_map,eval_map]
    exact hm
  rintro h _ ⟨x,hx,rfl⟩
  exact h K (RingHom.id K) x fun i _ hq => hq _ (hx i)

theorem family_equations (a : Vec K b) (S : Set (Vec K d)) :
    familyIdeal a (equations S) = rationalIdeal (Fin.append a '' S) := by
  ext P
  rw [rational_mem]
  change (∀ x ∈ S, eval x (substParams a d P) = 0) ↔ _
  simp only [substParams_eval,Set.forall_mem_image]

omit [CharZero K] in
theorem append_prime (a : Vec K b) {S : Set (Vec K d)} (hp : PrimeEquations S) :
    PrimeEquations (Fin.append a '' S) := by
  let φ : Poly K (b+d) →ₐ[K] Poly K d := aeval (Fin.append (C ∘ a) X)
  have h (P : Poly K (b+d)) : Vanishes (Fin.append a '' S) P ↔ Vanishes S (φ P) := by
    simp only [Vanishes,Set.forall_mem_image]
    have he (x : Vec K d) : eval x (φ P) = eval (Fin.append a x) P := by
      change aeval x (aeval _ P) = aeval (Fin.append a x) P
      rw [comp_aeval_apply]
      congr 2
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [-Fin.natAdd_eq_addNat]
    simp_rw [he]
  simp only [PrimeEquations,h,map_one,map_mul]
  exact ⟨hp.1,fun P Q => hp.2 _ _⟩

/-- Concrete affine model of a family over ℚ, presented by its prime
ideal and coordinate projection onto the first b coordinates. -/
structure ModelOverQ (a : Vec K b) (I : Ideal (Poly K d)) where
  J : Ideal (Poly ℚ (b+d))
  prime : J.IsPrime
  integral : Canonical.GeomPrime J
  base : Canonical.GeomPrime (parameterIdeal a)
  projection : Ideal.comap (rename (Fin.castAdd d) : Poly ℚ b →ₐ[ℚ] Poly ℚ (b+d)).toRingHom
    J = parameterIdeal a
  generic : Ideal.map (substParams a d) J = I

theorem model_over_Q {S : Set (Vec F d)} (hp : PrimeEquations S) :
    ∃ (b : ℕ) (a : Vec F b), Nonempty (ModelOverQ a (equations S)) := by
  obtain ⟨b,a,he⟩ := finite_parameters (equations S)
  refine ⟨b,a,⟨familyIdeal a (equations S),hp.isPrime.comap _,?_,parameter_integral a,
    base_of_family _ _ hp.isPrime,he⟩⟩
  rw [family_equations]
  exact geometric_rational (append_prime a hp)

end RDS.Ultra
