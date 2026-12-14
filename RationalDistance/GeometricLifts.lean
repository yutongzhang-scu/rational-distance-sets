import RationalDistance.Compare

/-! Transfer of the geometric covering statement to the affine obstruction.
This argument uses joint opens and works over arbitrary field extensions. -/
noncomputable section
namespace RDS
open MvPolynomial Set Filter
variable {K L : Type} [Field K] [Field L] {m d : ℕ}
    {S : Set (Vec K d)} {T : Set (Vec K (d+m))}

theorem geometric_as_closure (f : K →+* L) (S : Set (Vec K d)) :
    geometric f S = zar ((fun x => f ∘ x) '' S) := by
  letI := f.toAlgebra
  apply Subset.antisymm
  · intro y hy P hp
    exact density (K := K) P (fun x hx => hp _ ⟨x,hx,rfl⟩) hy
  · intro y hy P hp
    rw [← eval_map]
    apply hy
    rintro _ ⟨x,hx,rfl⟩
    rw [eval_map,← eval₂_comp,hp _ hx,map_zero]

theorem Dominates.geometric (f : K →+* L) (hd : Dominates S T) :
    Dominates (RDS.geometric f S) (RDS.geometric f T) := by
  letI := f.toAlgebra
  intro P hp
  obtain ⟨n,b,q,hb,hq⟩ := coefficient_blocks (K := K) P
  rw [hq] at hp ⊢
  intro x hx
  apply density (K := K) (S := S) _ _ hx
  intro s hs
  apply (eval_blocks hb q s).mpr
  intro i
  apply hd _ _ s hs
  rintro _ ⟨y,hy,rfl⟩
  apply (eval_blocks hb q (base y)).mp _ i
  exact hp _ ⟨_,geometric_mem f hy,rfl⟩

theorem geometric_locus (f : K →+* L) {p : Fin m → Poly K d}
    (ht : T ⊆ locus S p) :
    geometric f T ⊆ locus (geometric f S) (fun i => MvPolynomial.map f (p i)) := by
  rw [geometric_as_closure]
  apply (zar_mono (T := locus (geometric f S) (fun i => MvPolynomial.map f (p i))) _).trans
  · exact (zar_locus _ _).subset
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨subset_zar _ ?_,fun i => ?_⟩
  · intro P hp
    change eval₂ f (f ∘ base x) P = 0
    rw [← eval₂_comp,(ht hx).1 _ hp,map_zero]
  · rw [eval_map]
    change eval₂ f (f ∘ base x) (p i) = f (x _) ^ 2
    rw [← eval₂_comp,(ht hx).2 i,map_pow]

theorem distPoly_base_change (f : K →+* L) (G : Gram K d) (a : Vec K d) :
    MvPolynomial.map f (distPoly G a) = distPoly (G.map f) (f ∘ a) := by
  simp [distPoly]

/-- A geometric all-components conclusion. The test includes any irreducible
closed subset with dominant projection. No hypothesis about rational points. -/
def GeometricCovers (G : Gram L d) (X : Set (Vec L d)) (hp : PrimeEquations X) :=
  ∀ᶠ m : ℕ in atTop, ∀ᶠ a in (zGeneral hp).generic m,
    ∀ T ⊆ locus X (fun i => distPoly G (a i)), PrimeEquations T → Dominates X T →
      Canonical.gt L (d+m) (equations T)

theorem GeometricCovers.anchors (f : K →+* L) (bc : Canonical.GroundChange K)
    {G : Gram K d} (hs : PrimeEquations S)
    (h : GeometricCovers (G.map f) (geometric f S) (prime_geometric f hs)) :
    ∃ m : ℕ, ∃ a : Fin m → S, AllLifts (Canonical.gt K) S (fun i => distPoly G (a i).val) := by
  obtain ⟨m,hm⟩ := h.exists
  obtain ⟨a,ha⟩ := choose_anchors (zRealizes f hs) hm
  refine ⟨m,a,?_⟩
  intro T ht _ hp hd
  have hge := geometric_locus f ht
  simp only [distPoly_base_change] at hge
  have hc := ha (geometric f T) hge (prime_geometric f hp) (hd.geometric f)
  rw [geometric_ideal] at hc
  obtain ⟨hprime,hgt⟩ := hc
  apply (bc _ _ hp.isPrime hp.geometric L _ _).mp hgt
  refine ⟨f,hp.geometric L f,?_⟩
  exact ⟨AlgEquiv.refl⟩

theorem geometric_anchors
    (f : K →+* L) (bc : Canonical.GroundChange K)
    {G : Gram K d} (hs : PrimeEquations S)
    (h : GeometricCovers (G.map f) (geometric f S) (prime_geometric f hs)) :
    ∃ m : ℕ, ∃ a : Fin m → S, AllLifts (Canonical.gt K) S
      (fun i => distPoly G (a i).val) :=
  GeometricCovers.anchors f bc hs h

end RDS
