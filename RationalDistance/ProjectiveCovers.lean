import RationalDistance.CycleIntersection

/-! An application of the moving-divisor argument to the square-root
extension of an arbitrary incidence equation. The fields in SectionData
describe the original section, before its multiplicities are reduced. -/
noncomputable section
namespace RDS.Birational
open Filter Chord
variable {L R A B E : Type} [Field L] [Field R] [Field E] [Algebra L R]
    {k d : ℕ} {Y : Model L R k} {U : GeneralTuples A}

/-- Divisor of a nonzero section of a line bundle on a smooth product.
The trivializations at the test points use the given affine equation.
The symbols v and g are its values and differentials. -/
structure SectionData (Y : Model L R k) (U : GeneralTuples A)
    (H : Y.Point → A → L) (f : A → R) (v : B → E) (g : B → Vec E k) where
  n : ℕ
  m : Fin n → ℕ
  cycles : Cycles Y U n
  restriction : Restrictions cycles H
  trivialization : Trivialization cycles H m f
  incidence : Incidences cycles
  chart : B → LocalChart E k n
  products : Products restriction incidence chart
  value : ∀ a, v a = (chart a).ev ((chart a).germ m).full
  differential : ∀ a i, g a i = (chart a).diff i ((chart a).germ m).full

/-- Only finite extensions need to be tested. In characteristic zero the
different has order e-1 for each of their divisorial valuations. -/
def Model.Tame (Y : Model L R k) : Prop :=
  ∀ (E : Type) [Field E] [Algebra L E] (φ : R →ₐ[L] E),
    φ.toRingHom.Finite → Nonempty (Y.Extension φ)

variable [CharZero L] [IsAlgClosed L]

theorem square_extensions (p : Y.Positivity) (t : Y.Tame)
    (J : JetChart L k) [CharZero J.E]
    {H : Y.Point → A → L} {f : A → R}
    (D : SectionData Y U H f J.original J.jac)
    (h : Avoid (Y := Y) U H) (hk : 2 ≤ k) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ a in U.generic m, ∀ (E : Type) [Field E] [Algebra L E]
      (φ : R →ₐ[L] E), φ.toRingHom.Finite →
        (∀ i, ∃ z, φ (f (a i)) = z ^ 2) → Canonical.FieldGT L E := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : L) (show 0 < 2 by decide)
  have hb := D.products.odd_big (J := J) D.m h p hk z hz D.value D.differential
  let S := D.restriction.member h (oddWeights D.m)
  have hpos : 0 < k := by omega
  have I := D.restriction.incidence h (oddWeights D.m) D.incidence hpos
  have ho := D.restriction.odd h D.trivialization p hk
  filter_upwards [Model.odd_cover S p I hpos hb f ho] with m hm
  filter_upwards [hm] with a ha
  intro E _ _ φ hf hs
  obtain ⟨Z⟩ := t E φ hf
  exact ha E φ Z hs

variable {X : Set (Vec L d)} (hp : PrimeEquations X)
abbrev FunctionField {X : Set (Vec L d)} (hp : PrimeEquations X) :=
  letI := hp.isPrime
  FractionRing (CoordRing X)

def asFunction (q : Poly L d) : FunctionField hp :=
  letI := hp.isPrime
  algebraMap (CoordRing X) (FractionRing (CoordRing X)) (res X q)

theorem affine_covers (G : Gram L d) (J : JetChart L k) [CharZero J.E]
    (hk : 2 ≤ k) :
    letI := hp.isPrime
    ∀ (Y : Model L (FunctionField hp) k), Y.Positivity → Y.Tame →
      ∀ H : Y.Point → Vec L d → L, Avoid (Y := Y) (zGeneral hp) H →
      SectionData Y (zGeneral hp) H (fun a => asFunction hp (distPoly G a)) J.original J.jac →
      GeometricCovers G X hp := by
  letI := hp.isPrime
  intro Y p t H h D
  filter_upwards [square_extensions p t J D h hk] with m hm
  filter_upwards [hm] with a ha T ht hT hd
  letI := hT.isPrime
  obtain ⟨φ,hφ,hs⟩ := cover_field hp hT (fun i => distPoly G (a i)) ht hd
  exact ⟨hT.isPrime,ha (FractionRing (CoordRing T)) φ hφ hs⟩

end RDS.Birational
