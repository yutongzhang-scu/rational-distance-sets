import RationalDistance.Uniform

/-! # The one-dimensional case

In affine dimension at most one, no Bombieri--Lang input is needed.  A
one-dimensional rational-distance set with two distinct points forces the
Gram coefficient to be a square, so the whole rational line is compatible.
This gives an unconditional instance of the arithmetic structure theorem in
ambient dimension one, and hence its infinite-extension conclusion.
-/

noncomputable section
open Set
open Matrix
namespace RDS

private def lineChart (K : Type) [CommRing K] : Chart K 1 where
  cubic := false
  a := 0
  b := 0
  den := 1
  left := fun _ => Polynomial.X
  right := fun _ => 0

private lemma lineChart_domain {K : Type} [Field K] :
    (lineChart K).domain = {p : K × K | p.2 = 0} := by
  ext p
  simp [Chart.domain, Chart.source, lineChart]

private lemma lineChart_points {K : Type} [Field K] :
    (lineChart K).points = Set.univ := by
  ext x
  constructor
  · intro _
    simp
  · intro _
    refine ⟨(x 0, 0), ?_, ?_⟩
    · simp [lineChart_domain]
    · ext i
      fin_cases i
      simp [Chart.value, lineChart]

private lemma lineChart_good {K : Type} [Field K] [Infinite K] :
    (lineChart K).good := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp [lineChart] at h
  · refine ⟨(0, 0), ?_, (1, 0), ?_, ?_⟩
    · simp [lineChart_domain]
    · simp [lineChart_domain]
    · intro h
      have h0 := congrFun h 0
      norm_num [Chart.value, lineChart] at h0
  · have hi : (Set.range (fun x : K => (x, (0 : K)))).Infinite :=
      Set.infinite_range_of_injective (fun _ _ h => congrArg Prod.fst h)
    have hsub : Set.range (fun x : K => (x, (0 : K))) ⊆ (lineChart K).domain := by
      intro p hp
      obtain ⟨x, rfl⟩ := hp
      simp [lineChart_domain]
    exact Set.Infinite.mono hsub hi

private lemma lineChart_degree {K : Type} [Field K] :
    (lineChart K).degreeLE 1 := by
  constructor
  · simp [lineChart]
  · intro i
    fin_cases i
    constructor <;> simp [lineChart]

private lemma quad_one {K : Type} [Field K] (G : Gram K 1) (x : Vec K 1) :
    quad G x = G 0 0 * x 0 ^ 2 := by
  simp [quad, dotProduct, Matrix.mulVec]
  ring

private lemma square_coefficient_of_two_points {K : Type} [Field K]
    (G : Gram K 1) (S : Set (Vec K 1)) (hc : Compatible G S)
    {x y : Vec K 1} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    ∃ r : K, G 0 0 = r ^ 2 := by
  obtain ⟨z, hz⟩ := hc hx hy
  have hδ : x 0 - y 0 ≠ 0 := by
    intro h
    apply hxy
    ext i
    fin_cases i
    exact sub_eq_zero.mp h
  have hq : G 0 0 * (x 0 - y 0) ^ 2 = z ^ 2 := by
    simpa [quad_one] using hz
  refine ⟨z / (x 0 - y 0), ?_⟩
  calc
    G 0 0 = (G 0 0 * (x 0 - y 0) ^ 2) / (x 0 - y 0) ^ 2 := by
      field_simp
    _ = z ^ 2 / (x 0 - y 0) ^ 2 := by rw [hq]
    _ = (z / (x 0 - y 0)) ^ 2 := by
      field_simp

private lemma compatible_univ_one {K : Type} [Field K] (G : Gram K 1)
    (r : K) (hr : G 0 0 = r ^ 2) : Compatible G (Set.univ : Set (Vec K 1)) := by
  intro x _ y _
  refine ⟨r * (x 0 - y 0), ?_⟩
  rw [quad_one, hr]
  simp only [Pi.sub_apply]
  ring

/-- In dimension one, a compatible set with two distinct points is covered by
the whole affine line, represented by the line chart. -/
theorem bounded_one_dimensional {K : Type} [Field K] [Infinite K]
    (G : Gram K 1) (S : Set (Vec K 1)) (hc : Compatible G S) :
    Bounded G S 4 := by
  classical
  by_cases htwo : ∃ x ∈ S, ∃ y ∈ S, x ≠ y
  · obtain ⟨x, hx, y, hy, hxy⟩ := htwo
    obtain ⟨r, hr⟩ := square_coefficient_of_two_points G S hc hx hy hxy
    have hcu := compatible_univ_one G r hr
    refine ⟨0, 1, 1, Fin.elim0, fun _ => lineChart K, by norm_num, ?_, ?_, ?_⟩
    · intro i
      exact ⟨lineChart_good, lineChart_degree⟩
    · intro x hx
      simp [unionOf, lineChart_points]
    · simpa [unionOf, lineChart_points] using hcu
  · by_cases hS : S.Nonempty
    · obtain ⟨x, hx⟩ := hS
      have hsub : S ⊆ {x} := by
        intro y hy
        by_contra hne
        exact htwo ⟨x, hx, y, hy, Ne.symm hne⟩
      refine ⟨1, 0, 0, fun _ => x, Fin.elim0, by norm_num, ?_, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro y hy
        simpa [unionOf] using hsub hy
      · intro y hy z hz
        simp only [unionOf, Set.mem_setOf_eq, Fin.exists_fin_one,
          Fin.exists_fin_zero, or_false] at hy hz
        subst y
        subst z
        refine ⟨0, ?_⟩
        simp [quad]
    · refine ⟨1, 0, 0, fun _ => 0, Fin.elim0, by norm_num, ?_, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro x hx
        exact (hS ⟨x, hx⟩).elim
      · intro x hx y hy
        simp only [unionOf, Set.mem_setOf_eq, Fin.exists_fin_one,
          Fin.exists_fin_zero, or_false] at hx hy
        subst x
        subst y
        refine ⟨0, ?_⟩
        simp [quad]

/-- The paper's arithmetic structure conclusion is unconditional in ambient
dimension one.  The coordinate frame reduces to dimension zero or one, and
the latter is handled by `bounded_one_dimensional`. -/
theorem arithmetic_structure_one : ArithmeticStructure 1 4 := by
  intro S hdist hne
  obtain ⟨d, hd, A, hA, hc, _⟩ := coordinates hdist hne
  have hdim : d = 0 ∨ d = 1 := by omega
  rcases hdim with rfl | rfl
  · refine ⟨0, by omega, A, hA, ?_⟩
    classical
    refine ⟨1, 0, 0, fun _ => 0, Fin.elim0, by norm_num, ?_, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro x hx
      have hx0 : x = (0 : Vec ℚ 0) := Subsingleton.elim _ _
      subst x
      simp [unionOf]
    · intro x hx y hy
      have hxy : x = y := Subsingleton.elim x y
      subst y
      refine ⟨0, ?_⟩
      simp [quad]
  · refine ⟨1, by omega, A, hA, ?_⟩
    exact bounded_one_dimensional A.G (A.point ⁻¹' S) hc

private lemma vec_one_univ_infinite :
    (Set.univ : Set (Vec ℚ 1)).Infinite := by
  let f : ℚ → Vec ℚ 1 := fun q _ => q
  have hf : Function.Injective f := by
    intro a b hab
    exact congrFun hab 0
  have hrange : (Set.range f).Infinite := Set.infinite_range_of_injective hf
  exact Set.Infinite.mono (Set.subset_univ _) hrange

/-- In one coordinate, the single affine-line chart covers the entire real
coordinate space and has degree bound one. -/
theorem one_dimensional_curve_chart_cover (S : Set (Vec ℝ 1)) :
    ∃ C : Chart ℝ 1, C.good ∧ C.degreeLE 1 ∧ S ⊆ C.points := by
  refine ⟨lineChart ℝ, lineChart_good, lineChart_degree, ?_⟩
  intro x _
  simp [lineChart_points]

/-- In the real line, two distinct points already force the entire rational
coordinate line to be compatible. Thus the extension threshold is one. -/
theorem infinite_extension_one_sharp : Extension 1 1 := by
  intro S hdist hfinite hcard
  have hne : S.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨d, hd, A, hA, hc, -⟩ := coordinates hdist hne
  obtain ⟨x, hx, y, hy, hxy⟩ := (Set.one_lt_ncard hfinite).mp hcard
  obtain ⟨u, rfl⟩ := hA.2.2 hx
  obtain ⟨v, rfl⟩ := hA.2.2 hy
  have huv : u ≠ v := by
    intro huv
    apply hxy
    exact congrArg A.point huv
  have hdpos : 0 < d := by
    by_contra hn
    have hd0 : d = 0 := by omega
    subst d
    exact huv (Subsingleton.elim _ _)
  have hd1 : d = 1 := by omega
  subst d
  obtain ⟨r, hr⟩ :=
    square_coefficient_of_two_points A.G (A.point ⁻¹' S) hc
      (by simpa using hx) (by simpa using hy) huv
  let T : Set (Space 1) := A.point '' (Set.univ : Set (Vec ℚ 1))
  have hST : S ⊆ T := by
    intro z hz
    obtain ⟨w, rfl⟩ := hA.2.2 hz
    exact ⟨w, Set.mem_univ _, rfl⟩
  have hcompat : Compatible A.G (Set.univ : Set (Vec ℚ 1)) :=
    compatible_univ_one A.G r hr
  have hdistT : RationalDistances T :=
    (A.lift_compatible _).mpr hcompat
  have hTinf : T.Infinite := by
    dsimp [T]
    exact Set.Infinite.image A.injective.injOn vec_one_univ_infinite
  have hspan : affineSpan ℝ T = affineSpan ℝ S :=
    A.span_eq hA hST
  exact ⟨T, hST, hTinf, hdistT, hspan⟩

/-- Every finite rational-distance set in the real line with more than four
points extends to an infinite rational-distance set in the same affine span.
This follows from the sharper threshold-one result above. -/
theorem infinite_extension_one : Extension 1 4 := by
  intro S hdist hfinite hcard
  exact infinite_extension_one_sharp S hdist hfinite (by omega)

end RDS
