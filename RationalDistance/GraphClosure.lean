import RationalDistance.ResolvedPairing

/-! Linear equations of a projective graph and ordinary homogeneous
sections. The input about a resolution needs only containment in the
linear span of the image over the geometric field. -/
noncomputable section
namespace RDS.Chord
open MvPolynomial Set
variable {K L : Type} [Field K] [Field L] [Algebra K L] {d : ℕ}

/-- The linear polynomial defining the pullback of a hyperplane on
the graph. -/
def linearPoly (h : Poly K d) (l : Ambient K d →ₗ[K] K) :=
  C (l (1,0,0)) + (∑ i : Fin d, X i * C (l (0,Pi.single i 1,0))) + h * C (l (0,0,1))

lemma linear_expand (l : Ambient K d →ₗ[K] K) (v : Ambient K d) :
    l v = v.1 * l (1,0,0) + (∑ i, v.2.1 i * l (0,Pi.single i 1,0)) +
      v.2.2 * l (0,0,1) := by
  have e : v = v.1 • ((1,0,0) : Ambient K d) +
      (∑ i, v.2.1 i • ((0,Pi.single i 1,0) : Ambient K d)) +
      v.2.2 • ((0,0,1) : Ambient K d) := by
    ext i <;> simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [e]
  simp only [map_add,map_smul,map_sum,smul_eq_mul]

theorem linear_eval (h : Poly K d) (l : Ambient K d →ₗ[K] K) (x : Vec K d) :
    eval x (linearPoly h l) = l (graph h (RingHom.id K) x) := by
  rw [linear_expand]
  simp [linearPoly,graph]

theorem coord_linear (h : Poly K d) (l : Ambient K d →ₗ[K] K) (x : Vec L d)
    (f : L →ₗ[K] K) (z : L) :
    l (coord f (z • graph h (algebraMap K L) x)) =
      f (z * eval₂ (algebraMap K L) x (linearPoly h l)) := by
  have hm (a : K) (c : L) : f (c * algebraMap K L a) = f c * a := by
    rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  rw [linear_expand]
  simp only [linearPoly,eval₂_add,eval₂_C,eval₂_mul,eval₂_sum,eval₂_X,mul_add,Finset.mul_sum,
    map_add,map_sum,coord,graph,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
    Function.comp_apply,← mul_assoc,hm,mul_one]

theorem linear_graph_span [Infinite K] {I : Ideal (Poly K d)} {h : Poly K d}
    {S : Set (Vec L d)} (he : equations S = Ideal.map (MvPolynomial.map (algebraMap K L)) I)
    {v : Ambient L d}
    (hv : v ∈ Submodule.span L (graph h (algebraMap K L) '' S)) :
    affineGraphSpan I h v := by
  intro f l P hp hP
  have eq : P = linearPoly h l := by
    apply MvPolynomial.funext
    intro x
    rw [hP,linear_eval]
  subst P
  have hz : Vanishes S (MvPolynomial.map (algebraMap K L) (linearPoly h l)) :=
    show _ ∈ equations S from he.symm ▸ Ideal.mem_map_of_mem _ hp
  suffices ∀ z : L, l (coord f (z • v)) = 0 by simpa using this 1
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x,hx,rfl⟩ := hy
    intro z
    rw [coord_linear,← eval_map,hz x hx,mul_zero,map_zero]
  | zero => intro z; simp [coord,Function.comp_def]; exact map_zero l
  | add u v _ _ hu hv =>
    intro z
    have hadd : coord f (z • (u+v)) = coord f (z • u) + coord f (z • v) := by
      ext i <;> simp [coord,smul_add]
    rw [hadd,map_add,hu,hv,zero_add]
  | smul a y _ hy =>
    intro z
    rw [smul_smul]
    exact hy _

end RDS.Chord
