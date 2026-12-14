import RationalDistance.MainTheorem

/-! Transport of the charts through affine changes of coordinates. -/

noncomputable section
open Polynomial Set
namespace RDS
variable {K L : Type} [Field K] [Field L] {d n D : ℕ}

namespace Chart
variable (C : Chart K d) (f : K →+* L)

def push (o : Vec K n) (v : Fin d → Vec K n) : Chart K n where
  cubic := C.cubic
  a := C.a
  b := C.b
  den := C.den
  left := fun j => Polynomial.C (o j) * C.den + ∑ i, Polynomial.C (v i j) * C.left i
  right := fun j => ∑ i, Polynomial.C (v i j) * C.right i

lemma degree_push (o : Vec K n) (v : Fin d → Vec K n) (hd : C.degreeLE D)
    (hD : 0 < D) : (C.push o v).degreeLE D := by
  refine ⟨hd.1,fun j => ⟨natDegree_add_le_of_degree_le
    ((natDegree_C_mul_le _ _).trans hd.1) (natDegree_sum_le_of_forall_le _ _
      fun i _ => (natDegree_C_mul_le _ _).trans (hd.2 i).1),?_⟩⟩
  have h : ((C.push o v).right j).natDegree ≤ D - 1 :=
    natDegree_sum_le_of_forall_le Finset.univ (fun i => Polynomial.C (v i j) * C.right i) fun i _ =>
      (natDegree_C_mul_le (v i j) (C.right i)).trans (by have := (hd.2 i).2; omega)
  omega

lemma value_push (o : Vec K n) (v : Fin d → Vec K n) (p : K × K) (hp : p ∈ C.domain)
    (j : Fin n) : (C.push o v).value p j = (∑ i, C.value p i * v i j) + o j := by
  simp only [value, push, eval_add, eval_mul, eval_C, eval_finset_sum, Finset.mul_sum]
  rw [div_eq_iff hp.2, add_mul, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib]
  rw [add_comm (o j * _)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hq := hp.2
  field_simp

lemma degree_baseChange (hd : C.degreeLE D) : (C.baseChange f).degreeLE D :=
  ⟨natDegree_map_le.trans hd.1, fun i =>
    ⟨natDegree_map_le.trans (hd.2 i).1,(Nat.succ_le_succ natDegree_map_le).trans (hd.2 i).2⟩⟩

lemma smooth_baseChange (hs : C.smooth) : (C.baseChange f).smooth := by
  intro hc
  exact (by simpa [baseChange, map_ofNat] using (show f (4*C.a^3 + 27*C.b^2) ≠ 0 from
    (map_ne_zero_iff f f.injective).mpr (hs hc)))

lemma points_baseChange {x : Vec K d} (hx : x ∈ C.points) :
    (fun i => f (x i)) ∈ (C.baseChange f).points := by
  obtain ⟨p,hp,rfl⟩ := hx
  have ev (P : K[X]) : (P.map f).eval (f p.1) = f (P.eval p.1) := by
    rw [eval_map, eval₂_at_apply]
  refine ⟨(f p.1, f p.2), ⟨?_,?_⟩,?_⟩
  · have h := hp.1
    simp only [source,Set.mem_setOf_eq,baseChange] at h ⊢
    split at h <;> rename_i hc <;> simpa [hc] using congrArg f h
  · simp only [baseChange,ev]
    exact (map_ne_zero_iff f f.injective).mpr hp.2
  · funext i
    simp only [baseChange, value, ev, map_div₀, map_add, map_mul]

lemma good_of_infinite (hs : C.smooth) (hi : C.points.Infinite) : C.good := by
  obtain ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,hne⟩ := hi.nontrivial
  exact ⟨hs,⟨p,hp,q,hq,hne⟩,fun h => hi (h.image _)⟩

end Chart

def coord (x : Space n) : Vec ℝ n := EuclideanSpace.equiv (Fin n) ℝ x

lemma coord_injective : Function.Injective (coord (n := n)) :=
  (EuclideanSpace.equiv (Fin n) ℝ).injective

namespace Frame

def ambient (A : Frame n d) (C : Chart ℚ d) :=
  C.toReal.push (coord A.origin) (fun i => coord (A.v i))

lemma ambient_mem (A : Frame n d) (C : Chart ℚ d) {x : Vec ℚ d} (hx : x ∈ C.points) :
    coord (A.point x) ∈ (A.ambient C).points := by
  obtain ⟨p,hp,hpx⟩ := C.points_baseChange (Rat.castHom ℝ) hx
  refine ⟨p,hp,?_⟩
  funext j
  rw [ambient, Chart.toReal, Chart.value_push _ _ _ p hp, hpx]
  simp only [coord,point,map_add,map_sum,map_smul]
  simp

lemma ambient_properties (A : Frame n d) (C : Chart ℚ d)
    (hg : C.good) (hd : C.degreeLE D) :
    (A.ambient C).good ∧ (A.ambient C).degreeLE D := by
  have hD : 0 < D := by
    obtain ⟨p,_,q,_,hne⟩ := hg.2.1
    obtain ⟨i,_⟩ := Function.ne_iff.mp hne
    have := (hd.2 i).2
    omega
  refine ⟨Chart.good_of_infinite _ (C.smooth_baseChange (Rat.castHom ℝ) hg.1) ?_,
    C.toReal.degree_push _ _ (C.degree_baseChange _ hd) hD⟩
  have hi := (C.infinite_points hg).image (coord_injective.comp A.injective).injOn
  exact hi.mono (by rintro _ ⟨x,hx,rfl⟩; exact A.ambient_mem C hx)

end Frame
end RDS
