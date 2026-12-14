import RationalDistance.DescendLinear

/-! The nonzero quadratic term at a rational smooth point. The
underlying variety is presented by an ideal, not by its rational points. -/
noncomputable section
namespace RDS.Chord
open Filter MvPolynomial Matrix
variable {K L : Type} [Field K] [Field L] {d k : ℕ}
    {G : Gram K d} {T : Vec K k →ₗ[K] Vec K d} {f : K →+* L}

namespace Parameters
variable (B : TangentFrame G T f) (P : Parameters L k d B.combine)

def OnVariety (I : Ideal (Poly K d)) (p : Vec K d) :=
  ∀ y, ∀ q ∈ I, eval₂ (constants B P) (arc B P p y) q = 0

theorem leading_value (y : Vec P.R k) :
    P.res ((jet B P).strict y) = (P.res ∘ y) ⬝ᵥ (P.res ∘ y) := by
  change P.res (gramValue ((G.map f).map P.lift) (P.series y)) = _
  have hg : ((G.map f).map P.lift).map P.res = G.map f := Matrix.ext fun _ _ => P.retract _
  rw [map_gram,hg,P.expansion]
  exact B.tangent_quad _

theorem nonzero_on_base (hk : 0 < k) {I : Ideal (Poly K d)} {p : Vec K d}
    (hv : OnVariety B P I p) : distPoly G p ∉ I := by
  intro h
  let i : Fin k := ⟨0,hk⟩
  let e : Vec L k := Pi.single i 1
  let y : Vec P.R k := P.lift ∘ e
  have he : P.res ∘ y = e := funext fun _ => P.retract _
  have hneq : (jet B P).strict y ≠ 0 := by
    intro hz
    have eq := leading_value B P y
    rw [hz,map_zero,he] at eq
    simp [e] at eq
  have hx := hv y _ h
  rw [← eval_map,distPoly_base_change,eval_distPoly] at hx
  have hi := (jet B P).factor y
  rw [← atCenter B P p y,value_distance,← neg_sub,quad_neg] at hi
  have hn := (map_ne_zero_iff P.incl P.injective).mpr hneq
  exact (mul_ne_zero (pow_ne_zero 2 P.tne) hn) (hi.symm.trans hx)

end Parameters

/-- The rows of the graph closure satisfy all linear relations of the
original affine graph, including those defined only over the base. -/
structure GraphRows (I : Ideal (Poly K d)) (L : Type) [Field L] [Algebra K L]
    (h : Poly K d) where
  Point : Type
  rep : Point → Ambient L d
  valid : ∀ y, rep y ≠ 0
  linear : ∀ y, affineGraphSpan I h (rep y)

variable [Algebra K L] [IsAlgClosed L] [LinearOrder K] [IsStrictOrderedRing K]
    {I : Ideal (Poly K d)} {p : Vec K d} {X : Set (Vec L d)}

theorem basepoint_free (hg : Positive G) (hk : 0 < k)
    (hp : ∀ P ∈ I, eval p P = 0)
    (hs : PrimeEquations X)
    (he : equations X = Ideal.map (MvPolynomial.map (algebraMap K L)) I)
    (B : TangentFrame G T (algebraMap K L)) (P : Parameters L k d B.combine)
    (hv : Parameters.OnVariety B P I p)
    (Y : GraphRows I L (distPoly G 0)) :
    ∀ y, ∀ᶠ a in (zGeneral hs).generic 1,
      (chordKernel G hg.1 (algebraMap K L)).B (Y.rep y)
        (graph (distPoly G 0) (algebraMap K L) (a 0)) ≠ 0 := by
  intro y
  have hn := Parameters.nonzero_on_base B P hk hv
  filter_upwards [avoids_single_point hg I p hp hn hs he _ (Y.valid y) (Y.linear y)] with a ha
  rw [graph_quad]
  exact ha

end RDS.Chord
