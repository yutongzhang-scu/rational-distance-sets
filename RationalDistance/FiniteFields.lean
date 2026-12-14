import RationalDistance.GeometricLifts
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! Passing from affine projections to finite extensions of function fields. -/
noncomputable section
namespace RDS
open MvPolynomial
section
variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [IsDomain A] [IsDomain B]

theorem fraction_finite {F E : Type} [Field F] [Field E] [Algebra A F] [Algebra B E]
    [IsFractionRing A F] [IsFractionRing B E] [Algebra A B] [Module.Finite A B]
    [FaithfulSMul A B] (φ : F →+* E)
    (hφ : ∀ x, φ (algebraMap A F x) = algebraMap B E (algebraMap A B x)) :
    φ.Finite := by
  letI := φ.toAlgebra
  letI : Algebra A E := ((algebraMap B E).comp (algebraMap A B)).toAlgebra
  letI : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower A F E :=
    IsScalarTower.of_algebraMap_eq fun x => (hφ x).symm
  change Module.Finite F E
  apply Module.rank_lt_aleph0_iff.mp
  rw [Algebra.IsAlgebraic.rank_of_isFractionRing A F B E]
  exact Module.rank_lt_aleph0 A B

/-- The map on fraction fields and its computation on regular functions. -/
theorem finite_fields [Algebra.FiniteType K B] (u : A →ₐ[K] B)
    (hi : Function.Injective u)
    (hint : letI := u.toRingHom.toAlgebra
            ∀ y : B, IsIntegral A y) :
    ∃ φ : FractionRing A →ₐ[K] FractionRing B, φ.toRingHom.Finite ∧
      ∀ y, φ (algebraMap A _ y) = algebraMap B _ (u y) := by
  let g := (IsScalarTower.toAlgHom K B (FractionRing B)).comp u
  have hg : Function.Injective g :=
    (IsFractionRing.injective B (FractionRing B)).comp hi
  let φ : FractionRing A →ₐ[K] FractionRing B := IsFractionRing.liftAlgHom hg
  have hφ (x) : φ (algebraMap A (FractionRing A) x) =
      algebraMap B (FractionRing B) (u x) :=
    IsFractionRing.lift_algebraMap (g := g.toRingHom) hg x
  refine ⟨φ,?_,hφ⟩
  letI := u.toRingHom.toAlgebra
  letI : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun x => (u.commutes x).symm
  letI : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType K A B
  letI : Algebra.IsIntegral A B := ⟨hint⟩
  letI : Module.Finite A B := Algebra.IsIntegral.finite
  letI : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hi
  exact fraction_finite (A := A) (B := B) φ.toRingHom hφ
end

variable {L : Type} [Field L] {d m : ℕ} {S : Set (Vec L d)}
    {T : Set (Vec L (d+m))}

theorem cover_field (hs : PrimeEquations S) (ht : PrimeEquations T)
    (p : Fin m → Poly L d) (hl : T ⊆ locus S p) (hd : Dominates S T) :
    letI := hs.isPrime
    letI := ht.isPrime
    ∃ φ : FractionRing (CoordRing S) →ₐ[L] FractionRing (CoordRing T),
      φ.toRingHom.Finite ∧ ∀ i, ∃ z, φ (algebraMap (CoordRing S) _ (res S (p i))) = z ^ 2 := by
  letI := hs.isPrime
  letI := ht.isPrime
  obtain ⟨π⟩ := projection (S := S) (T := T) (by rintro _ ⟨x,hx,rfl⟩; exact (hl hx).1) hd
  have sq (i : Fin m) : π.pull (res S (p i)) = res T (X (Fin.natAdd d i)) ^ 2 := by
    rw [π.formula,Chord.square_equations p hl i]
  have hf := π.integral (fun i => ⟨_,sq i⟩)
  obtain ⟨φ,hφ,hres⟩ := finite_fields π.pull π.injective hf
  refine ⟨φ,hφ,fun i => ⟨algebraMap (CoordRing T) _ (res T (X (Fin.natAdd d i))),?_⟩⟩
  rw [hres,sq,map_pow]

end RDS
