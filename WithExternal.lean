import RationalDistance

/-! Optional trust boundary. The twelve inputs below are the project's
translations of external results. They are not checked imports of the
original formalizations. In particular the seventh input groups several
results of classical algebraic geometry. See docs/ASSUMPTIONS.md.

Use "import RationalDistance" to keep every input explicit. -/
namespace RDS
open Chord Canonical Ultra

namespace Literature
/-- 1. Generic smoothness and the Jacobian criterion over a perfect field. -/
axiom genericSmooth (K : Type) [Field K] [CharZero K] : GenericSmooth K

/-- 2. Tangent space as the dual of the cotangent space at a rational point. -/
axiom tangentDuality (K : Type) [Field K] [CharZero K] : TangentCotangent K

/-- 3. Pointed genus-zero and genus-one curves by Riemann–Roch. -/
axiom classification (K : Type) [Field K] [CharZero K] : References.Classification K

/-- 4. Projective linear action on the complete rational curve. -/
axiom lineAction (K : Type) [Field K] [CharZero K] : References.LineAction K

/-- 5. Rigidity, isogenies and the two-torsion of elliptic curves. -/
axiom ellipticAction (K : Type) [Field K] [CharZero K] : References.EllipticAction K

/-- 6. Completed smooth local rings and simple-root lifting. -/
axiom smoothParameters (K : Type) [Field K] [CharZero K] :
    FormalCoordinates K (AlgebraicClosure K)

/-- 7. Smooth projective resolution, valuation and Cartier divisor calculus,
including fiber dimensions and the local intersection formula. -/
axiom projectiveCalculus (K : Type) [Field K] [CharZero K] :
    ProjectiveCalculus K (AlgebraicClosure K)

/-- 8. Invariance of general type under extension of the ground field. -/
axiom pluricanonicalBaseChange (K : Type) [Field K] [CharZero K] : GroundChange K

/-- 9. Abramovich, fibered power theorem 0.1 over the complex numbers,
in the birational language of affine generic fibers. -/
axiom fiberedPower : ComplexFiberedPower

/-- 10. Abramovich, Lang maps and Harris's conjecture, Theorem 1.1. -/
axiom langMap : LangMap

/-- 11. Mazur's torsion theorem over the rationals. -/
axiom mazur : References.MazurBound

/-- 12. OpenAI, strong Bombieri–Lang, part (i), with properness of the
exceptional locus, on a common affine open of a smooth model. -/
axiom openAI : StrongChart
end Literature

namespace WithExternal
open Literature

/-- The same hypothesis as in the paper. This entry does not use input 12. -/
theorem paper_under_BL (bl : BombieriLang) (n : ℕ) (hn : 0 < n) :
    ∃ b B, ArithmeticStructure n b ∧ Presentation n b ∧ CurveCover n B ∧
      EquationCover n B ∧ Extension n B ∧
      ∀ S : Set (Space n), RationalDistances S →
        Algebra.trdeg ℂ (CoordRing (zar ((complexify ∘ coord) '' S))) ≤ 1 :=
  RDS.paper (genericSmooth F) (tangentDuality F) (classification F)
    (lineAction F) (ellipticAction F) (smoothParameters F) (projectiveCalculus F)
    (pluricanonicalBaseChange F) fiberedPower langMap mazur bl n hn

theorem paper (n : ℕ) (hn : 0 < n) :
    ∃ b B, ArithmeticStructure n b ∧ Presentation n b ∧ CurveCover n B ∧
      EquationCover n B ∧ Extension n B ∧
      ∀ S : Set (Space n), RationalDistances S →
        Algebra.trdeg ℂ (CoordRing (zar ((complexify ∘ coord) '' S))) ≤ 1 :=
  paper_under_BL (weak_of_strong openAI) n hn

theorem theorem_1_1 (n : ℕ) (hn : 0 < n) : MainConclusion n := by
  obtain ⟨_,B,_,_,hc,_,he,_⟩ := paper n hn
  exact ⟨B,hc,he⟩

theorem total_degree (n : ℕ) (hn : 0 < n) :
    ∃ B, Extension n B ∧ ∀ S : Set (Space n), RationalDistances S →
      ∃ (r : ℕ) (V : Fin r → Set (Vec ℂ n)), r ≤ B ∧
        (∀ i, LowGenusCurve (V i) (hilbertDegree (V i))) ∧
        ∑ i, hilbertDegree (V i) ≤ B ∧
        ∀ x ∈ S, ∃ i, complexify (coord x) ∈ V i := by
  obtain ⟨B,hc,he⟩ := theorem_1_1 n hn
  exact ⟨B,he,hc.total_degree⟩

theorem erdos_ulam {n : ℕ} (hn : 2 ≤ n) (S : Set (Space n))
    (hs : RationalDistances S) : ¬ Dense S := by
  obtain ⟨_,hc,_⟩ := theorem_1_1 n (by omega)
  exact hc.not_dense hn S hs

theorem theorem_1_2 (n : ℕ) (hn : 0 < n) :
    ∃ b, ArithmeticStructure n b ∧ Presentation n b := by
  obtain ⟨b,_,ha,hp,_⟩ := paper n hn
  exact ⟨b,ha,hp⟩

section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d k : ℕ} {I : Ideal (Poly K d)} {G : Gram K d} {S : Set (Vec K d)} {p : Vec K d}

theorem theorem_3_1 (hg : Positive G) (hi : I.IsPrime) (hgi : GeomPrime I)
    (hk : 2 ≤ k) (hd : Algebra.trdeg K (Poly K d ⧸ I) = (k : Cardinal))
    (T : SmoothAt I p k) :
    GeometricCovers (G.map (algebraMap K (AlgebraicClosure K))) (References.geometricPoints I)
      (References.prime_geometricPoints hgi) :=
  References.theorem_3_1 (smoothParameters K) (projectiveCalculus K) hg hi hgi hk hd T

theorem corollary_3_2 (hg : Positive G) (bl : AffineBL (gt K)) (hc : Compatible G S) :
    Algebra.trdeg K (CoordRing (zar S)) ≤ 1 :=
  References.corollary_3_2 (genericSmooth K) (smoothParameters K) (projectiveCalculus K)
    (pluricanonicalBaseChange K) hg bl hc

theorem proposition_4_2 (hf : CurveFiniteness (genus K)) (hc : Compatible G S)
    (hd : Algebra.trdeg K (CoordRing S) ≤ 1) : Completion G S :=
  References.proposition_4_2 (genericSmooth K) (tangentDuality K) (classification K)
    (lineAction K) (ellipticAction K) hf hc hd
end

theorem lemma_5_1 (bl : BombieriLang) : AffineBL (gt F) :=
  lang_lemma_5_1 fiberedPower langMap (pluricanonicalBaseChange F) bl

theorem ultrapower_BL : AffineBL (gt F) := lemma_5_1 (weak_of_strong openAI)

end WithExternal
end RDS
