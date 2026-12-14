import RationalDistance.Resolution
import RationalDistance.Orders
import RationalDistance.Projective

/-! §3. Comparing the resolved model to the actual equations. -/
noncomputable section
namespace RDS.Chord
open Filter Set MvPolynomial
variable {K : Type} [Field K] {d : ℕ} {S : Set (Vec K d)}

def DivisorOrders.affine (M : Model S) (V : DivisorOrders M.B S) (P : Vec K d → Poly K d) :=
  ∀ᶠ b in M.U.generic 1, ∀ x ∈ S, M.emb ∘ x = b 0 →
    ∀ q, V.ord (M.emb ∘ x) q (res S (P x)) = (M.B.order (M.emb ∘ x) q : ℤ)

/-- Use the finite projection and orders of pullbacks of arbitrary
affine functions. The factor of two is obtained from the equations in
the coordinate ring, and is not part of the normalization input. -/
theorem compare (bc : Canonical.GroundChange K) (G : Gram K d) (M : Model S)
    (V : DivisorOrders M.B S) (hn : ExistsNormalization V)
    (hord : DivisorOrders.affine M V (distPoly G)) :
    Comparison (Canonical.gt K) G M := by
  filter_upwards [hn] with m hm
  have ho := M.U.each (fun b => ∀ x ∈ S, M.emb ∘ x = b →
    ∀ q, V.ord (M.emb ∘ x) q (res S (distPoly G x)) =
      (M.B.order (M.emb ∘ x) q : ℤ)) hord m
  filter_upwards [hm,ho] with b hb h
  intro a he T _ hp hd hbase hs
  subst b
  obtain ⟨p⟩ := projection hbase hd
  let P := fun i => res S (distPoly G (a i).val)
  have hsq (i : Fin m) : p.pull (P i) = res T (X (Fin.natAdd d i)) ^ 2 := by
    unfold P
    rw [p.formula,hs]
  obtain ⟨Z⟩ := hb T hp hp.geometric p (p.integral fun i => ⟨_,hsq i⟩)
  refine ⟨Z.Z,⟨Z.cover,?_⟩,bc _ _ hp.isPrime hp.geometric _ _ Z.field⟩
  apply Z.squarePullback V P
  · exact fun i => h i (a i).val (a i).property rfl
  exact fun i => ⟨_,hsq i⟩

end RDS.Chord

