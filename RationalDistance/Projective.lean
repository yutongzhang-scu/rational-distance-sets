import RationalDistance.JointOpen
import RationalDistance.Chord

/-! No base points for the hyperplane sections of the quadric.
The argument works over any extension of the ordered ground field. -/
noncomputable section
namespace RDS.Chord
open Matrix Set MvPolynomial Filter
variable {K L : Type} [Field K] [Field L] [Algebra K L] {d : ℕ}

def coord (f : L →ₗ[K] K) (v : Ambient L d) : Ambient K d :=
  (f v.1,f ∘ v.2.1,f v.2.2)

def spanOver (W : Submodule K (Ambient K d)) (L : Type) [Field L] [Algebra K L] :=
  {v : Ambient L d | ∀ f : L →ₗ[K] K, coord f v ∈ W}

lemma dual_zero {x : L} (h : ∀ f : L →ₗ[K] K, f x = 0) : x = 0 := by
  let B := Module.Free.chooseBasis K L
  apply B.repr.injective
  ext i
  simpa [Module.Basis.coord_apply] using h (B.coord i)

lemma ambient_zero {v : Ambient L d} (h : ∀ f : L →ₗ[K] K, coord f v = 0) : v = 0 := by
  apply Prod.ext
  · exact dual_zero (K := K) (fun f => congrArg Prod.fst (h f))
  apply Prod.ext
  · funext i
    exact dual_zero (K := K) (fun f => congrFun (congrArg (fun x => x.2.1) (h f)) i)
  exact dual_zero (K := K) (fun f => congrArg (fun x => x.2.2) (h f))

omit [Algebra K L] in
lemma map_quad (f : K →+* L) (G : Gram K d) (x : Vec K d) :
    f (quad G x) = quad (G.map f) (f ∘ x) := by
  rw [quad,quad,RingHom.map_dotProduct]
  exact congrArg (dotProduct _) (funext (f.map_mulVec G x))

lemma project_pair (f : L →ₗ[K] K) (G : Gram K d) (v : Ambient L d) (x : Vec K d) :
    f (pair (G.map (algebraMap K L)) v (w (G.map (algebraMap K L)) (algebraMap K L ∘ x))) =
      pair G (coord f v) (w G x) := by
  have hm (u : L) (a : K) : f (u * algebraMap K L a) = f u * a := by
    rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  have he : G.map (algebraMap K L) *ᵥ (algebraMap K L ∘ x) =
      algebraMap K L ∘ (G *ᵥ x) := (funext ((algebraMap K L).map_mulVec G x)).symm
  simp only [pair,w,coord,← map_quad,he,mul_one,map_sub,map_add,hm,two_mul,dotProduct,
    map_sum,Function.comp_apply]

omit [Algebra K L] in
lemma annihilate_span {G : Gram K d} {S : Set (Vec K d)} (v : Ambient K d)
    (h : ∀ x ∈ S, pair G v (w G x) = 0) :
    ∀ y ∈ Submodule.span K (w G '' S), pair G v y = 0 := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x,hx,rfl⟩ := hy
    exact h x hx
  | zero => simp [pair]
  | add a b _ _ ha hb =>
    simp only [pair,Prod.fst_add,Prod.snd_add,mulVec_add,dotProduct_add] at *
    linear_combination ha + hb
  | smul c a _ ha =>
    simp only [pair,Prod.smul_fst,Prod.smul_snd,mulVec_smul,dotProduct_smul,smul_eq_mul] at *
    linear_combination c * ha

omit [Algebra K L] in
def hyperplanePoly (G : Gram L d) (v : Ambient L d) : Poly L d :=
  C v.1 * distPoly G 0 + C v.2.2 -
    2 * ∑ i, C (v.2.1 i) * ∑ j, C (G i j) * X j

omit [Algebra K L] in
lemma hyperplanePoly_eval (G : Gram L d) (v : Ambient L d) (x : Vec L d) :
    eval x (hyperplanePoly G v) = pair G v (w G x) := by
  simp [hyperplanePoly,pair,w,dotProduct,Matrix.mulVec]

variable [LinearOrder K] [IsStrictOrderedRing K] {G : Gram K d} {S : Set (Vec K d)}

theorem no_base_point (hg : Positive G) (hi : S.Infinite)
    (v : Ambient L d) (hv : v ≠ 0)
    (hw : v ∈ spanOver (Submodule.span K (w G '' S)) L) :
    ∃ x ∈ S, pair (G.map (algebraMap K L)) v
      (w (G.map (algebraMap K L)) (algebraMap K L ∘ x)) ≠ 0 := by
  by_contra! h
  apply hv
  apply ambient_zero (K := K)
  intro f
  apply span_of_dense hg hi (Submodule.span K (w G '' S))
    (fun x hx => Submodule.subset_span (mem_image_of_mem _ hx)) _ (hw f)
  apply annihilate_span
  intro x hx
  rw [← project_pair,h x hx,map_zero]

theorem avoid_hyperplane (hg : Positive G) (hi : S.Infinite) (hs : PrimeEquations S)
    (v : Ambient L d) (hv : v ≠ 0)
    (hw : v ∈ spanOver (Submodule.span K (w G '' S)) L) :
    ∀ᶠ a in (zGeneral (prime_geometric (algebraMap K L) hs)).generic 1,
      pair (G.map (algebraMap K L)) v (w (G.map (algebraMap K L)) (a 0)) ≠ 0 := by
  obtain ⟨x,hx,hn⟩ := no_base_point hg hi v hv hw
  let p := hyperplanePoly (G.map (algebraMap K L)) v
  refine ⟨fun a => eval (a 0) p,Joint.single p,⟨fun _ => algebraMap K L ∘ x,
    fun _ => geometric_mem _ hx,?_⟩,?_⟩
  · simpa only [p,hyperplanePoly_eval] using hn
  intro a _ ha
  simpa only [p,hyperplanePoly_eval] using ha

end RDS.Chord


