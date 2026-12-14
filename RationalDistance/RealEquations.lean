import RationalDistance.GeometricMain
import RationalDistance.JointOpen

namespace RDS
open MvPolynomial
variable {n b : ℕ}

theorem LowGenusCurve.real_equations {V : Set (Vec ℂ n)} (h : LowGenusCurve V b) :
    ∃ s : Finset (Poly ℝ n), ∀ y, y ∈ V ↔
      ∀ p ∈ s, eval₂ (algebraMap ℝ ℂ) y p = 0 := by
  classical
  obtain ⟨S,hS⟩ := h.realForm
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian (equations S)
  refine ⟨s,?_⟩
  intro y
  rw [← hS]
  constructor
  · intro hy p hp
    have hp' : p ∈ equations S := by rw [← hs]; exact Submodule.subset_span hp
    rw [← eval_map]
    apply hy
    rintro _ ⟨x,hx,rfl⟩
    rw [eval_map]
    exact geometric_mem (algebraMap ℝ ℂ) hx p hp'
  · intro hy P hP
    apply density (K := ℝ) (S := S) P (fun x hx => hP _ ⟨x,hx,rfl⟩)
    intro p hp
    change p ∈ equations S at hp
    rw [← hs] at hp
    have he : Submodule.span (Poly ℝ n) (↑s : Set (Poly ℝ n)) ≤
        RingHom.ker (eval₂Hom (algebraMap ℝ ℂ) y) :=
      Submodule.span_le.mpr fun q hq => hy q hq
    exact he hp

def EquationCover (n B : ℕ) : Prop :=
  ∀ S : Set (Space n), RationalDistances S →
    ∃ (r : ℕ) (s : Fin r → Finset (Poly ℝ n)) (b : Fin r → ℕ),
      (∀ i, LowGenusCurve {y | ∀ p ∈ s i, eval₂ (algebraMap ℝ ℂ) y p = 0} (b i)) ∧
      (∑ i, b i) ≤ B ∧ ∀ x ∈ S, ∃ i, ∀ p ∈ s i, eval (coord x) p = 0

theorem CurveCover.equations {B : ℕ} (h : CurveCover n B) : EquationCover n B := by
  classical
  intro S hs
  obtain ⟨r,V,b,hV,hb,hc⟩ := h S hs
  choose s he using fun i => (hV i).real_equations
  refine ⟨r,s,b,?_,hb,?_⟩
  · intro i
    have e : V i = {y | ∀ p ∈ s i, eval₂ (algebraMap ℝ ℂ) y p = 0} :=
      Set.ext (he i)
    rw [← e]
    exact hV i
  intro x hx
  obtain ⟨i,hi⟩ := hc x hx
  refine ⟨i,fun p hp => ?_⟩
  have hz := (he i _).mp hi p hp
  apply (algebraMap ℝ ℂ).injective
  rw [map_zero,eval₂_comp]
  exact hz

end RDS
