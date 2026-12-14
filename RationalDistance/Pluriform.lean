import RationalDistance.FiberPower
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-! A valuation-ring definition of regular pluricanonical forms.
The coefficient of dx₁ ∧ ... ∧ dxₖ is expressed in a dual frame of
derivations of a function field. This keeps the predicates independent
of a choice of projective model. -/
noncomputable section
namespace RDS.Canonical
open Matrix Set
variable {K L : Type} [Field K] [Field L] [Algebra K L] {k : ℕ}

structure Coordinates (K L : Type) [Field K] [Field L] [Algebra K L] (k : ℕ) where
  x : Fin k → L
  basis : IsTranscendenceBasis K x
  D : Fin k → Derivation K L L
  dual : ∀ i j, D i (x j) = if i = j then 1 else 0

/-- A valuation subring containing the constants. Such a ring
automatically has fraction field L. -/
def ValuationRing (R : Subalgebra K L) : Prop :=
  ∀ z : L, z ∈ R ∨ z⁻¹ ∈ R

def Coordinates.jac (c : Coordinates K L k) (y : Fin k → L) : L :=
  (Matrix.of fun i j => c.D i (y j)).det

def lattice (c : Coordinates K L k) (R : Subalgebra K L) : Submodule R L :=
  Submodule.span R {z | ∃ y : Fin k → L, (∀ i, y i ∈ R) ∧ c.jac y = z}

def Regular (c : Coordinates K L k) (m : ℕ) (s : L) : Prop :=
  ∀ R : Subalgebra K L, ValuationRing R → s ∈ lattice c R ^ m

/-- A pluricanonical subsystem with k algebraically independent ratios. -/
def Pencil (c : Coordinates K L k) (m : ℕ) : Prop :=
  ∃ s : L, s ≠ 0 ∧ Regular c m s ∧ ∃ f : Fin k → L,
    AlgebraicIndependent K f ∧ ∀ i, Regular c m (f i * s)

def FieldGT (K L : Type) [Field K] [Field L] [Algebra K L] : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ c : Coordinates K L k, ∃ m : ℕ, 0 < m ∧ Pencil c m

/-- Only the three classes 0, 1 and ≥2 are used. For curves with dense
rational points, two independent regular differentials have a nonconstant
ratio and conversely. -/
def genusClass (K L : Type) [Field K] [Field L] [Algebra K L] : ℕ := by
  classical
  exact if ∃ c : Coordinates K L 1, Pencil c 1 then 2
    else if ∃ (c : Coordinates K L 1) (s : L), s ≠ 0 ∧ Regular c 1 s then 1 else 0

theorem high_genus (h : 2 ≤ genusClass K L) : FieldGT K L := by
  unfold genusClass at h
  split at h
  next hp =>
    obtain ⟨c,hc⟩ := hp
    exact ⟨1,one_pos,c,1,one_pos,hc⟩
  split at h <;> omega

def gt (K : Type) [Field K] : BirationalType K :=
  fun d (I : Ideal (Poly K d)) => ∃ _h : I.IsPrime, FieldGT K (FractionRing (Poly K d ⧸ I))

def genus (K : Type) [Field K] : Genus K := by
  classical
  exact fun d I => if _h : I.IsPrime then genusClass K (FractionRing (Poly K d ⧸ I)) else 0

theorem genus_criterion (K : Type) [Field K] : GenusCriterion (gt K) (genus K) := by
  intro d S hs hg
  have hp := hs.2.1.isPrime
  unfold genus at hg
  rw [dif_pos hp] at hg
  exact ⟨hp,high_genus hg⟩

/-- A chart is geometrically integral if its base change to any
extension is a domain. -/
def GeomPrime {d : ℕ} (I : Ideal (Poly K d)) : Prop :=
  ∀ (E : Type) [Field E] (f : K →+* E), (Ideal.map (MvPolynomial.map f) I).IsPrime

def target (W : Ultra.NumberChart) : Prop :=
  GeomPrime W.ideal ∧ gt W.L W.n W.ideal

def BombieriLang : Prop := Ultra.WeakBL target

end RDS.Canonical

