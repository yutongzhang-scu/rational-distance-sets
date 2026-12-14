import RationalDistance.Taylor

/-! Assembly of §3 from the geometry of symmetric hyperplane sections.
The input is independent of positivity, distance sets, and ramification.
No assertion about the general type of the covers is in this interface. -/
noncomputable section
namespace RDS.Chord
open Filter Set MvPolynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L] {k d : ℕ}
    {S : Set (Vec K d)} {h : Poly K d}

/-- A family issued from the odd part of an effective incidence
divisor on a smooth projective model, with the restriction of the
affine equation recorded for the general member. -/
structure DivisorGeometry (S : Set (Vec K d)) (L : Type) [Field L] [Algebra K L]
    (k : ℕ) (U : GeneralTuples (Vec L d)) (P : Vec K d → Poly K d) where
  D : Moving.Family L (Vec L d) U k
  N : Numerical D
  B : Branch D
  V : DivisorOrders B S
  regular : ∀ᶠ b in U.generic 1, ∀ x ∈ S, algebraMap K L ∘ x = b 0 →
    ∀ q, V.ord (algebraMap K L ∘ x) q (res S (P x)) =
      (B.order (algebraMap K L ∘ x) q : ℤ)
  normalization : ExistsNormalization V

/-- Data attached to a resolution of a graph, indexed by arbitrary
symmetric sections. The jet test in the last field certifies the
values and differential by identities with a polynomial in one
variable, before the implicit function theorem is used. -/
structure ProjectiveGeometry (X : GraphModel S L h k)
    (U : GeneralTuples (Vec L d)) where
  parameters : ∀ (H : Gram K d) (B : TangentFrame H X.T (algebraMap K L)),
    Parameters L k d B.combine
  sections : ∀ s : Kernel h (algebraMap K L), FreeSection X s U →
    DivisorGeometry S L k U s.sectionAt
  intersection : ∀ (s : Kernel h (algebraMap K L)) (hs : FreeSection X s U) (H : Gram K d) (B : TangentFrame H X.T (algebraMap K L)), Parameters.Equation B (parameters H B) X.p s.P →
    Nonempty (Intersection (sections s hs).N (Parameters.jet B (parameters H B)))

/-- External geometric construction for graph embeddings. The
comparison with the polynomial equations is proved separately. -/
def GraphGeometry (K : Type) [Field K] : Prop :=
  ∀ (d : ℕ) (S : Set (Vec K d)) (hp : PrimeEquations S),
    Canonical.GeomPrime (equations S) → ∀ k : ℕ, 2 ≤ k →
    Algebra.trdeg K (CoordRing S) = (k : Cardinal) →
    ∀ h : Poly K d, ∃ (L : Type) (_lf : Field L) (_al : Algebra K L)
      (_ch : CharZero L) (_ac : IsAlgClosed L) (X : GraphModel S L h k),
      Nonempty (ProjectiveGeometry X (zGeneral (prime_geometric (algebraMap K L) hp)))

theorem resolve [LinearOrder K] [IsStrictOrderedRing K] (geo : GraphGeometry K)
    (bc : Canonical.GroundChange K) : Resolution (Canonical.gt K) := by
  intro d G S hg hi hs hd _ _
  obtain ⟨k,hk⟩ := trdeg_nat S
  rw [hk] at hd
  have hk' : 2 ≤ k := by exact_mod_cast hd
  obtain ⟨L,lf,al,ch,ac,X,⟨Y⟩⟩ := geo d S hs hs.geometric k hk' hk (distPoly G 0)
  let f := algebraMap K L
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : L) (show 0 < 2 by decide)
  let s := chordKernel G hg.1 f
  have hf := free_chord hg hi hs X
  let D := Y.sections s hf
  obtain ⟨B⟩ := tangent_frame hg X.T X.immersive f
  let P := Y.parameters G B
  obtain ⟨I⟩ := Y.intersection s hf G B (Parameters.chord_equation B P X.p hg.1)
  let M : Model S := {
    L := L
    emb := f
    root := z
    sqrt := hz
    k := k
    dim := hk
    U := zGeneral (prime_geometric f hs)
    opens := zRealizes _ hs
    D := D.D
    N := D.N
    B := D.B
    J := Parameters.jet B P
    extChar := P.char
    I := I }
  exact ⟨M,compare bc G M D.V D.normalization D.regular⟩

end RDS.Chord

