import RationalDistance.GeneralPosition

/-! §3. The quadric compactification. We use an elementary argument
for the radical of the span which avoids passage to a real closure. -/
noncomputable section
namespace RDS.Chord
open Matrix
variable {K : Type} [Field K] {d : ℕ}
abbrev Ambient (K : Type) (d : ℕ) := K × Vec K d × K
def w (G : Gram K d) (x : Vec K d) : Ambient K d := (1,x,quad G x)
def pair (G : Gram K d) (u v : Ambient K d) :=
  u.1*v.2.2 + u.2.2*v.1 - 2*(u.2.1 ⬝ᵥ G *ᵥ v.2.1)

lemma polar (G : Gram K d) (sym : ∀ i j, G i j = G j i) (x y : Vec K d) :
    x ⬝ᵥ G *ᵥ y = y ⬝ᵥ G *ᵥ x := by
  have h : Gᵀ = G := Matrix.ext fun i j => sym j i
  rw [dotProduct_mulVec, ← mulVec_transpose, h, dotProduct_comm]

lemma distance (G : Gram K d) (sym : ∀ i j, G i j = G j i) (x y : Vec K d) :
    pair G (w G x) (w G y) = quad G (x-y) := by
  simp only [pair,w,quad,mulVec_sub,sub_dotProduct,dotProduct_sub]
  rw [polar G sym y x]
  ring

lemma isotropic (G : Gram K d) (x : Vec K d) : pair G (w G x) (w G x) = 0 := by
  simp [pair,w,quad]
  ring

variable [LinearOrder K] [IsStrictOrderedRing K] {G : Gram K d}

omit [IsStrictOrderedRing K] in
theorem definite (hg : Positive G) {x : Vec K d} (hx : quad G x = 0) : x = 0 :=
  of_not_not fun h => (hg.2 x h).ne' hx

/-- The only isotropic vectors orthogonal to w(p) are proportional to it. -/
theorem tangent_radical (hg : Positive G) (p : Vec K d) (v : Ambient K d)
    (hv : pair G v v = 0) (hp : pair G v (w G p) = 0) : v = v.1 • w G p := by
  rcases v with ⟨s,x,t⟩
  simp only [pair,w,mul_one] at hv hp
  have he : x = s • p := by
    apply sub_eq_zero.mp
    apply definite hg
    simp only [quad,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,
      smul_dotProduct,dotProduct_smul,smul_eq_mul]
    rw [polar G hg.1 p x]
    unfold quad at hp
    linear_combination s * hp - hv / 2
  subst x
  simp only [smul_dotProduct,smul_eq_mul,quad] at hp
  have ht : t = s * quad G p := by unfold quad; linear_combination hp
  simp [w,ht]

/-- Any subspace containing w(p) and a vector pairing nontrivially
with it is nondegenerate. -/
theorem radical_zero (hg : Positive G) (p : Vec K d) (u v : Ambient K d)
    (hu : pair G (w G p) u ≠ 0) (hv : pair G v v = 0)
    (hp : pair G v (w G p) = 0) (h : pair G v u = 0) : v = 0 := by
  have he := tangent_radical hg p v hv hp
  have hx : v.1 * pair G (w G p) u = 0 := by
    calc
      _ = pair G (v.1 • w G p) u := by
        simp only [pair,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_dotProduct]
        ring
      _ = 0 := (congrArg (fun z => pair G z u) he.symm).trans h
  exact he.trans (by rw [or_iff_not_imp_right.mp (mul_eq_zero.mp hx) hu, zero_smul])

theorem span_nondegenerate (hg : Positive G) (W : Submodule K (Ambient K d))
    (p : Vec K d) (hp : w G p ∈ W) (hu : ∃ u ∈ W, pair G (w G p) u ≠ 0) :
    ∀ v ∈ W, (∀ u ∈ W, pair G v u = 0) → v = 0 := by
  obtain ⟨u,hm,hn⟩ := hu
  exact fun v hv h => radical_zero hg p u v hn (h v hv) (h _ hp) (h _ hm)

theorem span_of_dense (hg : Positive G) {S : Set (Vec K d)} (hi : S.Infinite)
    (W : Submodule K (Ambient K d)) (h : ∀ x ∈ S, w G x ∈ W) :
    ∀ v ∈ W, (∀ u ∈ W, pair G v u = 0) → v = 0 := by
  obtain ⟨p,hp⟩ := hi.nonempty
  obtain ⟨x,hx,hne⟩ : ∃ x ∈ S, x ≠ p := by
    by_contra! hh
    exact hi ((Set.finite_singleton p).subset fun y hy => hh y hy)
  apply span_nondegenerate hg W p (h p hp)
  exact ⟨_,h x hx,by rw [distance G hg.1]; exact (hg.2 _ (sub_ne_zero.mpr hne.symm)).ne'⟩

end RDS.Chord


