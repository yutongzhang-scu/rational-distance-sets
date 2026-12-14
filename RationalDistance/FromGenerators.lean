import RationalDistance.CurveGerms

/-! Recover a cofinite chart on a curve from standard generators of its
function field. The image lies on the original curve even at additional
points of the chart, by the finite-zero-set lemma. -/
noncomputable section
namespace RDS.CurveSet
open Filter Set Polynomial
variable {K E : Type} [Field K] [Field E] [Algebra K E] {d : ℕ} {S : Set (Vec K d)}

theorem rep_germ (u : Values S) : ∃ f, u = vals S f :=
  Germ.inductionOn u fun f => ⟨f,rfl⟩

theorem chart_from_values (G : StandardGenerators K E)
    (f : E →+* Values S) (hc : ∀ c : K, f (algebraMap K E c) = vals S (fun _ => c))
    (hp : ∀ x u, f x = vals S u → ∀ p : K[X], f (aeval x p) = vals S (fun t => p.eval (u t)))
    (hn : ∀ x, x ≠ 0 → ∀ u, f x = vals S u → ∀ᶠ t in cofinite, u t ≠ 0)
    (z : Fin d → E) (hz : ∀ i, f (z i) = vals S (fun t => t.val i)) :
    ∃ C : Chart K d, C.smooth ∧ (S \ C.points).Finite := by
  obtain ⟨q,a,b,hq,he⟩ := G.common z
  obtain ⟨x,hx⟩ := rep_germ (f G.x)
  obtain ⟨y,hy⟩ := rep_germ (f G.y)
  let T : Chart K d := ⟨G.cubic,G.a,G.b,q,a,b⟩
  have hs : ∀ᶠ t in cofinite, (x t, y t) ∈ T.source := by
    have h := G.relation
    change ∀ᶠ t in cofinite, if G.cubic then
      (y t)^2 = (x t)^3 + G.a * x t + G.b else y t = 0
    split at h
    next he =>
      simp only [he,if_true]
      have H := congrArg f h
      rw [map_pow,map_add,map_add,map_pow,map_mul,hx,hy,hc,hc,
        ← map_pow,← map_pow,← map_mul,← map_add,← map_add] at H
      exact Germ.coe_eq.mp H
    next he =>
      simp only [if_neg he]
      rw [h,map_zero] at hy
      exact Germ.coe_eq.mp (show vals S y = vals S 0 from hy.symm.trans (map_zero _).symm)
  have hd := hn _ hq _ (hp G.x x hx q)
  have hall : ∀ᶠ t in cofinite, ∀ i, t.val i * q.eval (x t) =
      (a i).eval (x t) + y t * (b i).eval (x t) := by
    apply eventually_all.mpr
    intro i
    have H := congrArg f (he i)
    rw [map_mul,map_add,map_mul,hz,hy,hp G.x x hx,hp G.x x hx,hp G.x x hx,
      ← map_mul,← map_mul,← map_add] at H
    exact Germ.coe_eq.mp H
  have hh : ∀ᶠ t : S in cofinite, t.val ∈ T.points := by
    filter_upwards [hs,hd,hall] with t ht hq' hv
    refine ⟨(x t, y t),⟨ht,hq'⟩,?_⟩
    funext i
    exact (div_eq_iff hq').mpr (hv i).symm
  refine ⟨T,G.smooth,?_⟩
  apply ((eventually_cofinite.mp hh).image Subtype.val).subset
  exact fun t ht => ⟨⟨t,ht.1⟩,ht.2,rfl⟩

theorem chart_from_generators (hs : CurveSet S) :
    letI := hs.2.1.isPrime
    StandardGenerators K (FractionRing (CoordRing S)) →
    ∃ C : Chart K d, C.smooth ∧ C.points ⊆ zar S ∧ (S \ C.points).Finite := by
  letI := hs.2.1.isPrime
  intro G
  obtain ⟨T,ht,hf⟩ := chart_from_values G hs.functions hs.constants hs.polynomial
    hs.generically_ne _ hs.coordinate
  refine ⟨T,ht,?_,hf⟩
  intro x hx P hv
  by_contra hn
  have hfin := T.finite_section P ⟨x,hx,hn⟩
  apply hs.1
  apply (hf.union hfin).subset
  intro t hu
  by_cases h : t ∈ T.points
  · exact Or.inr ⟨h,hv _ hu⟩
  exact Or.inl ⟨hu,h⟩

end RDS.CurveSet
