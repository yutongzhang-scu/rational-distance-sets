import RationalDistance.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Finite

/-! §5. An explicit nonprincipal ultrapower and transfer of the matrix and
set predicates. Arbitrary subsets are treated as extra relation symbols. -/
noncomputable section
open Filter Matrix
namespace RDS.Ultra

abbrev U := hyperfilter ℕ
abbrev F := Germ (U : Filter ℕ) ℚ
abbrev lim : (ℕ → ℚ) →+* F := Germ.coeRingHom (U : Filter ℕ)

variable {d : ℕ}

lemma lim_eq (a b : ℕ → ℚ) : lim a = lim b ↔ ∀ᶠ j in U, a j = b j :=
  Germ.coe_eq

lemma lim_ne (a b : ℕ → ℚ) : lim a ≠ lim b ↔ ∀ᶠ j in U, a j ≠ b j :=
  (not_congr (lim_eq a b)).trans Ultrafilter.eventually_not.symm

lemma lim_surj : Function.Surjective lim := by
  intro x
  exact Germ.inductionOn x fun a => ⟨a,rfl⟩

lemma eventually_forall_seq {α : Type} [Nonempty α] {P : ℕ → α → Prop} :
    (∀ᶠ j in U, ∀ a, P j a) ↔ ∀ a : ℕ → α, ∀ᶠ j in U, P j (a j) := by
  constructor
  · exact fun h a => h.mono fun j hj => hj (a j)
  intro h
  by_contra hbad
  have hbad' := Ultrafilter.eventually_not.mpr hbad
  simp only [not_forall] at hbad'
  obtain ⟨a,ha⟩ := Filter.skolem.mp hbad'
  exact (Ultrafilter.eventually_not.mp ha) (h a)

lemma eventually_exists_fin {ι : Type} [Finite ι] {P : ℕ → ι → Prop} :
    (∀ᶠ j in U, ∃ i, P j i) ↔ ∃ i, ∀ᶠ j in U, P j i := by
  rw [← not_iff_not]
  simp only [← Ultrafilter.eventually_not, not_exists, eventually_all]

def vec (a : ℕ → Vec ℚ d) : Vec F d := fun i => lim fun j => a j i

theorem vec_surj : Function.Surjective (vec (d := d)) := by
  intro x
  choose a ha using fun i => lim_surj (x i)
  exact ⟨fun j i => a i j, funext ha⟩

theorem vec_eq (a b : ℕ → Vec ℚ d) :
    vec a = vec b ↔ ∀ᶠ j in U, a j = b j := by
  simp only [funext_iff, vec, lim_eq, eventually_all]

lemma vec_ne (a b : ℕ → Vec ℚ d) :
    vec a ≠ vec b ↔ ∀ᶠ j in U, a j ≠ b j :=
  (not_congr (vec_eq a b)).trans Ultrafilter.eventually_not.symm

def matrix (G : ℕ → Gram ℚ d) : Gram F d :=
  Matrix.of fun i k => lim fun j => G j i k

lemma lim_sum {ι : Type} [Fintype ι] (f : ℕ → ι → ℚ) :
    lim (fun j => ∑ i, f j i) = ∑ i, lim (fun j => f j i) := by
  rw [← map_sum]
  congr 1
  ext
  simp

lemma quad_vec (G : ℕ → Gram ℚ d) (a : ℕ → Vec ℚ d) :
    quad (matrix G) (vec a) = lim (fun j => quad (G j) (a j)) := by
  have lm (x y : ℕ → ℚ) : lim (fun j => x j * y j) = lim x * lim y := rfl
  simp only [quad, dotProduct, mulVec, vec, matrix, of_apply, lim_sum, lm]

lemma positive (G : ℕ → Gram ℚ d) (h : ∀ j, Positive (G j)) :
    Positive (matrix G) := by
  constructor
  · intro i k
    exact (lim_eq _ _).mpr (.of_forall fun j => (h j).1 i k)
  intro x hx
  obtain ⟨a,rfl⟩ := vec_surj x
  rw [quad_vec]
  have ha := (vec_ne a 0).mp hx
  exact Germ.coe_pos.mpr (ha.mono fun j hj => (h j).2 _ hj)

def internal (S : ℕ → Set (Vec ℚ d)) : Set (Vec F d) :=
  {x | ∃ a : ℕ → Vec ℚ d, vec a = x ∧ ∀ᶠ j in U, a j ∈ S j}

lemma mem_internal (S : ℕ → Set (Vec ℚ d)) (a : ℕ → Vec ℚ d) :
    vec a ∈ internal S ↔ ∀ᶠ j in U, a j ∈ S j := by
  constructor
  · rintro ⟨b,hb,h⟩
    exact ((vec_eq b a).mp hb).mp (h.mono fun _ hj he => he ▸ hj)
  · exact fun h => ⟨a,rfl,h⟩

lemma subset_internal (S T : ℕ → Set (Vec ℚ d)) :
    internal S ⊆ internal T ↔ ∀ᶠ j in U, S j ⊆ T j := by
  simp only [Set.subset_def]
  rw [vec_surj.forall, eventually_forall_seq]
  simp only [mem_internal, Ultrafilter.eventually_imp]

lemma square (G : ℕ → Gram ℚ d) (a b : ℕ → Vec ℚ d) :
    (∃ z : F, quad (matrix G) (vec a - vec b) = z ^ 2) ↔
      ∀ᶠ j in U, ∃ z : ℚ, quad (G j) (a j - b j) = z ^ 2 := by
  change (∃ z : F, quad (matrix G) (vec (a - b)) = z ^ 2) ↔ _
  rw [quad_vec, lim_surj.exists, Filter.skolem]
  exact exists_congr fun z => by rw [← map_pow]; exact lim_eq _ _

theorem compatible (G : ℕ → Gram ℚ d) (S : ℕ → Set (Vec ℚ d)) :
    Compatible (matrix G) (internal S) ↔ ∀ᶠ j in U, Compatible (G j) (S j) := by
  unfold Compatible
  rw [vec_surj.forall, eventually_forall_seq]
  refine forall_congr' fun a => ?_
  rw [mem_internal, Ultrafilter.eventually_imp, vec_surj.forall, eventually_forall_seq]
  simp only [mem_internal, Ultrafilter.eventually_imp, square]

end RDS.Ultra
