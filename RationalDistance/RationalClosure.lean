import RationalDistance.JointOpen
import RationalDistance.GeometricLifts

/-! Rational models of affine sets in an elementary extension of ℚ.
A polynomial over ℚ that vanishes at all rational solutions also vanishes
at every solution over the ultrapower. This holds for arbitrary ideals
by Noetherianity. -/
noncomputable section
namespace RDS.Ultra
open MvPolynomial Set
variable {K : Type} [Field K] [CharZero K] {n d r b : ℕ}

def rationalIdeal (Z : Set (Vec K n)) : Ideal (Poly ℚ n) :=
  Ideal.comap (MvPolynomial.map (algebraMap ℚ K)) (equations Z)

theorem rational_mem {P : Poly ℚ n} {Z : Set (Vec K n)} :
    P ∈ rationalIdeal Z ↔ ∀ z ∈ Z, eval₂ (algebraMap ℚ K) z P = 0 := by
  change Vanishes Z (MvPolynomial.map (algebraMap ℚ K) P) ↔ _
  simp only [Vanishes,eval_map]

theorem rational_prime {Z : Set (Vec K n)} (hz : PrimeEquations Z) :
    (rationalIdeal Z).IsPrime := hz.isPrime.comap _

def ratPoints (J : Ideal (Poly ℚ n)) := {x : Vec ℚ n | ∀ P ∈ J, eval x P = 0}

theorem transfer_ideal (J : Ideal (Poly ℚ n)) {P : Poly ℚ n} (h : Vanishes (ratPoints J) P)
    (x : Vec F n) (hx : ∀ q ∈ J, eval₂ (algebraMap ℚ F) x q = 0) :
    eval₂ (algebraMap ℚ F) x P = 0 := by
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian J
  have hq : (algebraMap ℚ F) = diag := Subsingleton.elim _ _
  rw [hq] at hx ⊢
  apply transfer_closed s P _ x
  · exact fun q hq => hx q (by rw [← hs]; exact Submodule.subset_span hq)
  intro y hy
  apply h y
  intro q hmem
  rw [← hs] at hmem
  have hl : Submodule.span (Poly ℚ n) (↑s : Set (Poly ℚ n)) ≤ RingHom.ker (eval y) :=
    Submodule.span_le.mpr fun u hu => hy u hu
  exact hl hmem

theorem rational_density (Z : Set (Vec F n)) :
    equations (ratPoints (rationalIdeal Z)) = rationalIdeal Z := by
  ext P
  exact ⟨fun h => rational_mem.mpr (fun x hx =>
    transfer_ideal _ h x (fun q hq => rational_mem.mp hq x hx)),
    fun h x hx => hx P h⟩

omit [CharZero K] in
theorem prime_of_equations {S : Set (Vec K d)} (h : (equations S).IsPrime) :
    PrimeEquations S := ⟨h.one_notMem,fun _ _ => h.mem_or_mem⟩

theorem geometric_rational {Z : Set (Vec F n)} (hz : PrimeEquations Z) :
    Canonical.GeomPrime (rationalIdeal Z) := by
  have hp := rational_prime hz
  rw [← rational_density Z] at hp ⊢
  exact (prime_of_equations hp).geometric

/-- Concatenate a parameter tuple and r blocks of d variables. -/
def pack (a : Vec K b) (x : Fin r → Vec K d) : Vec K (b+r*d) :=
  Fin.append a (Function.uncurry x ∘ finProdFinEquiv.symm)

def cylinder (a : Vec K b) (S : Set (Vec K d)) (r : ℕ) : Set (Vec K (b+r*d)) :=
  {z | ∃ x : Fin r → Vec K d, (∀ i, x i ∈ S) ∧ z = pack a x}

omit [CharZero K] in
theorem pack_poly (a : Vec K b) (P : Poly K (b+r*d)) :
    Joint (fun x : Fin r → Vec K d => eval (pack a x) P) := by
  let v : Fin (b+r*d) → MvPolynomial (Fin r × Fin d) K :=
    Fin.append (C ∘ a) (X ∘ finProdFinEquiv.symm)
  refine ⟨aeval v P,?_⟩
  intro x
  change aeval (pack a x) P = aeval (Function.uncurry x) (aeval v P)
  rw [comp_aeval_apply]
  congr 2
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [pack,v,-Fin.natAdd_eq_addNat]

omit [CharZero K] in
theorem prime_cylinder (a : Vec K b) {S : Set (Vec K d)} (hs : PrimeEquations S)
    (r : ℕ) : PrimeEquations (cylinder a S r) := by
  constructor
  · obtain ⟨x,hx⟩ := hs.nonempty
    intro h
    simpa using h (pack a (fun _ : Fin r => x)) ⟨_,fun _ => hx,rfl⟩
  intro P Q h
  by_contra! hn
  unfold Vanishes at hn
  push_neg at hn
  obtain ⟨⟨_,⟨x,hx,rfl⟩,hp⟩,⟨_,⟨y,hy,rfl⟩,hq⟩⟩ := hn
  obtain ⟨z,hz,he,hf⟩ := intersect_product hs (pack_poly a P).separate
    (pack_poly a Q).separate x y hx hy hp hq
  exact mul_ne_zero he hf ((map_mul _ _ _).symm.trans (h _ ⟨z,hz,rfl⟩))

end RDS.Ultra
