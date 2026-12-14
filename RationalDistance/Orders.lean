import RationalDistance.Incidence
import RationalDistance.IntegralProjection

/-! Orders of rational functions on a normalized model. The data for
a finite cover are specified for all regular functions on the affine
model, independently of a presentation by Kummer equations. -/
noncomputable section
namespace RDS
open Set MvPolynomial Filter
variable {K : Type} [Field K] {d m k : ℕ} {S : Set (Vec K d)}
    {T : Set (Vec K (d+m))}

namespace Canonical

/-- The function field of a base change, up to an isomorphism over
the extended ground field. -/
def GeometricField {n : ℕ} (I : Ideal (Poly K n)) (L E : Type)
    [Field L] [Field E] [Algebra L E] : Prop :=
  ∃ f : K →+* L, ∃ _hp : (Ideal.map (MvPolynomial.map f) I).IsPrime,
    Nonempty (E ≃ₐ[L] FractionRing (Poly L n ⧸ Ideal.map (MvPolynomial.map f) I))

/-- Invariance of general type under extension of constants.
The usual proof uses base change for global sections of each
pluricanonical sheaf on a smooth projective model. -/
def GroundChange (K : Type) [Field K] : Prop :=
  ∀ n (I : Ideal (Poly K n)), I.IsPrime → GeomPrime I →
    ∀ (L E : Type) [Field L] [Field E] [Algebra L E],
    GeometricField I L E → (FieldGT L E ↔ gt K n I)

end Canonical

namespace Chord
variable {L A : Type} [Field L] {U : GeneralTuples A} {D : Moving.Family L A U k}

/-- Orders are totalized by assigning zero to the zero function.
The power formula is then valid on the entire affine ring. -/
structure DivisorOrders (B : Branch D) (S : Set (Vec K d)) where
  ord : ∀ a, B.Prime a → CoordRing S → ℤ

variable {B : Branch D} (V : DivisorOrders B S)

/-- A regular model of a finite extension, with a map to the smooth
base. Each divisorial center lying in a member of the family is a
prime of that member. Pullback multiplies orders by the index. -/
structure Normalized (p : Projection S T) (a : Fin m → A) where
  Z : Moving.Source k
  field : Canonical.GeometricField (equations T) Z.ground Z.field
  cover : D.cover m a Z
  ord : Z.Prime → CoordRing T → ℤ
  square : ∀ F y, ord F (y^2) = 2*ord F y
  center : ∀ F, (Z.loc F).active.Nonempty → (Z.loc F).divisorial →
    0 < (Z.loc F).index ∧ ∃ (i : Fin m) (q : B.Prime (a i)),
      ∀ y, ord F (p.pull y) = (Z.loc F).index * V.ord _ q y

theorem Normalized.squarePullback {p : Projection S T} {a : Fin m → A}
    (Z : Normalized V p a) (P : Fin m → CoordRing S)
    (ho : ∀ i q, V.ord (a i) q (P i) = (B.order (a i) q : ℤ))
    (hs : ∀ i, ∃ y, p.pull (P i) = y^2) : SquarePullback B a Z.Z := by
  intro F hn hd
  obtain ⟨hp,i,q,hq⟩ := Z.center F hn hd
  obtain ⟨y,hy⟩ := hs i
  have he := hq (P i)
  rw [ho,hy,Z.square] at he
  refine ⟨hp,i,q,(Z.ord F y).toNat,?_⟩
  have h : ((Z.Z.loc F).index : ℤ) * (B.order (a i) q : ℤ) ≥ 0 := by positivity
  have hr : 0 ≤ Z.ord F y := by omega
  exact_mod_cast (show ((Z.Z.loc F).index : ℤ) * (B.order (a i) q : ℤ) =
    2 * ((Z.ord F y).toNat : ℤ) by rw [Int.toNat_of_nonneg hr,he])

/-- Resolution of the normalization for an arbitrary finite projection.
The cover has not been required to satisfy square equations. -/
def ExistsNormalization (V : DivisorOrders B S) :=
  ∀ᶠ m in (atTop : Filter ℕ), ∀ᶠ b in U.generic m,
    ∀ (T : Set (Vec K (d+m))), PrimeEquations T → Canonical.GeomPrime (equations T) →
      ∀ p : Projection S T, p.finite → Nonempty (Normalized V p b)

end Chord
end RDS


