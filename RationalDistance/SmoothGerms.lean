import RationalDistance.ProjectiveCovers
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Affine smooth points, tangent parameters, and the equations used on
a projective model. All polynomial tests are on the defining ideal. -/
noncomputable section
namespace RDS.Chord
open MvPolynomial Filter
variable {K L E : Type} [Field K] [Field L] [Field E]
    {d k : ℕ} {I : Ideal (Poly K d)} {p : Vec K d}

/-- Any immersion identifying the tangent space with the kernel of the
Jacobian of the defining ideal. For a k-dimensional integral variety,
its existence at a rational point is the smoothness criterion. -/
structure SmoothAt (I : Ideal (Poly K d)) (p : Vec K d) (k : ℕ) where
  point : ∀ q ∈ I, eval p q = 0
  T : Vec K k →ₗ[K] Vec K d
  immersion : Function.Injective T
  space : ∀ v, v ∈ LinearMap.range T ↔
    ∀ q ∈ I, ∑ j, v j * eval p (pderiv j q) = 0

/-- Generic smoothness for an integral affine variety over a perfect field,
in its Jacobian formulation. -/
def GenericSmooth (K : Type) [Field K] : Prop :=
  ∀ (d : ℕ) (I : Ideal (Poly K d)), I.IsPrime → ∀ k : ℕ,
    Algebra.trdeg K (Poly K d ⧸ I) = (k : Cardinal) →
    ∃ q ∉ I, ∀ p : Vec K d, (∀ u ∈ I, eval p u = 0) → eval p q ≠ 0 →
      Nonempty (SmoothAt I p k)

theorem smooth_point (sm : GenericSmooth K) {S : Set (Vec K d)}
    (hs : PrimeEquations S) (hk : Algebra.trdeg K (CoordRing S) = (k : Cardinal)) :
    ∃ p ∈ S, Nonempty (SmoothAt (equations S) p k) := by
  obtain ⟨q,hq,hu⟩ := sm d (equations S) hs.isPrime k hk
  change ¬Vanishes S q at hq
  unfold Vanishes at hq
  push_neg at hq
  obtain ⟨p,hp,hn⟩ := hq
  exact ⟨p,hp,hu _ (fun _ h => h p hp) hn⟩

/-- A point in every ground-field open containing the center. -/
def Specializes (I : Ideal (Poly K d)) (p : Vec K d) (e : K →+* E) (y : Vec E d) :=
  (∀ q ∈ I, eval₂ e y q = 0) ∧ ∀ q, eval p q ≠ 0 → eval₂ e y q ≠ 0

def sumDir (v : Fin k → Vec L d) (x : Vec L k) := ∑ i, x i • v i

/-- Completion at a smooth rational point in a basis of tangent directions.
A simple zero in the special fiber lifts to the formal parameter space. -/
def FormalSmooth (K L : Type) [Field K] [Field L] [Algebra K L] : Prop :=
  ∀ (d k : ℕ) (I : Ideal (Poly K d)) (p : Vec K d), I.IsPrime →
    Algebra.trdeg K (Poly K d ⧸ I) = (k : Cardinal) →
    ∀ (S : SmoothAt I p k) (b : Module.Basis (Fin k) K (Vec K k)) (c : Fin k → L),
      (∀ i, c i ≠ 0) →
      let v := fun i => c i • (algebraMap K L ∘ S.T (b i))
      ∃ P : Parameters L k d (sumDir v), ∀ y,
        let e := P.incl.comp (P.lift.comp (algebraMap K L))
        Specializes I p e (e ∘ p + P.t • (P.incl ∘ P.series y))

def slice (Q : Poly K (d+d)) (e : K →+* L) (a : Vec L d) : Poly L d :=
  eval₂Hom (C.comp e) (Fin.append X (C ∘ a)) Q

theorem slice_distance (G : Gram K d) (e : K →+* L) (a : Vec L d) :
    slice (distanceKernel G) e a = distPoly (G.map e) a := by
  simp [slice,distanceKernel,distPoly,-Fin.natAdd_eq_addNat]

def linearTerm (Q : Poly K (d+d)) (e : K →+* E) (x y v : Vec E d) (r : E) : Prop :=
  ∃ b : E, ∀ s : E, value Q e (x + s • v) y =
      value Q e x y + s * r + s^2*b

theorem linearTerm.unique [CharZero E] {Q : Poly K (d+d)} {e : K →+* E}
    {x y v : Vec E d} {r s : E}
    (hr : linearTerm Q e x y v r) (hs : linearTerm Q e x y v s) : r = s := by
  obtain ⟨a,ha⟩ := hr
  obtain ⟨b,hb⟩ := hs
  have h₁ := (ha 1).symm.trans (hb 1)
  have h₂ := (ha (-1)).symm.trans (hb (-1))
  linear_combination (h₁ - h₂) / 2

end RDS.Chord
