import RationalDistance.Components

/-! Affine Kummer equations and extraction of a dense irreducible piece.
Everything in this file works with actual polynomial evaluations. -/
noncomputable section
open Set MvPolynomial
namespace RDS
variable {K : Type} [Field K] {d m : ℕ}

def distPoly (G : Gram K d) (a : Vec K d) : Poly K d :=
  ∑ i, (X i - C (a i)) * ∑ j, C (G i j) * (X j - C (a j))

@[simp] lemma eval_distPoly (G : Gram K d) (x a : Vec K d) :
    eval x (distPoly G a) = quad G (x - a) := by
  simp [distPoly,quad,dotProduct,Matrix.mulVec]

def base (z : Vec K (d+m)) : Vec K d := z ∘ Fin.castAdd m

def locus (S : Set (Vec K d)) (p : Fin m → Poly K d) : Set (Vec K (d+m)) :=
  {z | base z ∈ zar S ∧ ∀ i, eval (base z) (p i) = z (Fin.natAdd d i) ^ 2}

def test (V : Set (Vec K d)) (p : Fin m → Poly K d) : Set (Vec K d) :=
  {x ∈ V | ∀ i, ∃ y, eval x (p i) = y ^ 2}

theorem project_locus (S : Set (Vec K d)) (p : Fin m → Poly K d) :
    base '' locus S p = test (zar S) p := by
  ext x
  constructor
  · rintro ⟨z,⟨hx,hz⟩,rfl⟩
    exact ⟨hx,fun i => ⟨_,hz i⟩⟩
  rintro ⟨hx,hy⟩
  choose y h using hy
  have hb : base (Fin.append x y) = x := funext (Fin.append_left x y)
  refine ⟨Fin.append x y,⟨hb.symm ▸ hx,fun i => ?_⟩,hb⟩
  rw [hb,Fin.append_right,h]

theorem zar_locus (S : Set (Vec K d)) (p : Fin m → Poly K d) :
    zar (locus S p) = locus S p := by
  refine Subset.antisymm ?_ (subset_zar _)
  intro z hz
  constructor
  · intro P hp
    have h := hz (rename (Fin.castAdd m) P) (by
      intro w hw
      rw [eval_rename]
      exact hw.1 P hp)
    rw [eval_rename] at h
    exact h
  intro i
  have h := hz (rename (Fin.castAdd m) (p i) - (X (Fin.natAdd d i))^2) (by
    intro w hw
    rw [map_sub,eval_rename,map_pow,eval_X,sub_eq_zero]
    exact hw.2 i)
  rw [map_sub,eval_rename,map_pow,eval_X,sub_eq_zero] at h
  exact h

def Dominates (S : Set (Vec K d)) (T : Set (Vec K (d+m))) : Prop :=
  ∀ P, Vanishes (base '' T) P → Vanishes S P

lemma dense_lift_piece {S : Set (Vec K d)} (hi : S.Infinite) (hp : PrimeEquations S)
    (Z : Set (Vec K (d+m))) (hd : Dominates S Z) :
    ∃ T ⊆ Z, T.Infinite ∧ PrimeEquations T ∧ Dominates S T := by
  classical
  have aux (A : Set (Vec K (d+m))) :
      Dominates S A → ∃ T ⊆ A, T.Infinite ∧ PrimeEquations T ∧ Dominates S T := by
    refine prime_induction (fun A : Set (Vec K (d+m)) => Dominates S A →
      ∃ T ⊆ A, T.Infinite ∧ PrimeEquations T ∧ Dominates S T) ?_ ?_ ?_ A
    · intro B hf h
      obtain ⟨x,hx,hn⟩ := hi.exists_notMem_finite (hf.image base)
      have hex (y : base '' B) : ∃ i, x i ≠ y.val i := Function.ne_iff.mp
        (fun he => hn (he.symm ▸ y.property))
      choose i hne using hex
      letI := (hf.image base).fintype
      let P : Poly K d := ∏ y : base '' B, (X (i y) - C (y.val (i y)))
      have hv : Vanishes (base '' B) P := by
        intro b hb
        simp only [P,map_prod,map_sub,eval_X,eval_C]
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨b,hb⟩ : base '' B)) (sub_self _)
      have h0 := h P hv x hx
      simp only [P,map_prod,map_sub,eval_X,eval_C] at h0
      exact (Finset.prod_ne_zero_iff.mpr (fun y _ => sub_ne_zero.mpr (hne y)) h0).elim
    · exact fun B hb hpb h => ⟨B,Subset.rfl,hb,hpb,h⟩
    intro B C hB hC h
    have hor : Dominates S B ∨ Dominates S C := by
      by_contra! hn
      unfold Dominates at hn
      push_neg at hn
      obtain ⟨⟨P,hP,hp'⟩,Q,hQ,hq'⟩ := hn
      have hmul : Vanishes (base '' (B ∪ C)) (P*Q) := by
        rintro _ ⟨z,hz,rfl⟩
        rw [map_mul]
        rcases hz with hb | hc
        · rw [hP _ (mem_image_of_mem _ hb),zero_mul]
        rw [hQ _ (mem_image_of_mem _ hc),mul_zero]
      exact (hp.2 P Q (h _ hmul)).elim hp' hq'
    rcases hor with hb | hc
    · obtain ⟨T,ht,hT⟩ := hB hb
      exact ⟨T,ht.trans subset_union_left,hT⟩
    obtain ⟨T,ht,hT⟩ := hC hc
    exact ⟨T,ht.trans subset_union_right,hT⟩
  exact aux Z hd

theorem dense_square_lift {S : Set (Vec K d)} (hi : S.Infinite) (hp : PrimeEquations S)
    (p : Fin m → Poly K d) (hs : ∀ x ∈ S, ∀ i, ∃ y, eval x (p i) = y^2) :
    ∃ T ⊆ locus S p, T.Infinite ∧ PrimeEquations T ∧ Dominates S T := by
  apply dense_lift_piece hi hp
  intro P h x hx
  rw [project_locus] at h
  exact h x ⟨subset_zar _ hx,hs x hx⟩

end RDS
