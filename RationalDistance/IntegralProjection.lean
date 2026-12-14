import RationalDistance.GeometricPrime

/-! Finite projection from any irreducible piece of a multiquadratic
cover. The base ring injects and every new coordinate is integral. -/
noncomputable section
namespace RDS
open MvPolynomial Set Algebra
variable {K : Type} [Field K] {d m : ℕ}

structure Projection (S : Set (Vec K d)) (T : Set (Vec K (d+m))) where
  pull : CoordRing S →ₐ[K] CoordRing T
  formula : ∀ P, pull (res S P) = res T (rename (Fin.castAdd m) P)
  injective : Function.Injective pull

def Projection.finite {S : Set (Vec K d)} {T : Set (Vec K (d+m))} (p : Projection S T) :=
  letI := p.pull.toRingHom.toAlgebra
  ∀ y : CoordRing T, IsIntegral (CoordRing S) y

theorem projection {S : Set (Vec K d)} {T : Set (Vec K (d+m))}
    (hb : base '' T ⊆ zar S) (hd : Dominates S T) : Nonempty (Projection S T) := by
  let f := (res T).comp (rename (R := K) (Fin.castAdd m : Fin d → Fin (d+m)))
  have hf (P : Poly K d) : f P = 0 ↔ Vanishes S P := by
    change res T (rename (Fin.castAdd m) P) = 0 ↔ _
    rw [res_zero]
    constructor
    · intro h
      apply hd
      rintro _ ⟨x,hx,rfl⟩
      simpa only [eval_rename] using h x hx
    intro h x hx
    rw [eval_rename]
    exact hb (mem_image_of_mem _ hx) P h
  let g := Ideal.Quotient.liftₐ (equations S) f (fun P hp => (hf P).mpr hp)
  have h (P : Poly K d) : g (res S P) = f P := rfl
  refine ⟨g,fun _ => rfl,?_⟩
  intro x y hxy
  apply sub_eq_zero.mp
  have he : g (x-y) = 0 := by rw [map_sub,hxy,sub_self]
  obtain ⟨P,hP⟩ := Ideal.Quotient.mkₐ_surjective K (equations S) (x-y)
  change res S P = _ at hP
  rw [← hP,h] at he
  exact hP.symm.trans (res_zero.mpr ((hf P).mp he))

theorem Projection.integral {S : Set (Vec K d)} {T : Set (Vec K (d+m))}
    (p : Projection S T) (h : ∀ i : Fin m, ∃ y, p.pull y = res T (X (Fin.natAdd d i)) ^ 2) :
    p.finite := by
  letI := p.pull.toRingHom.toAlgebra
  have hbase (y) : IsIntegral (CoordRing S) (p.pull y) :=
    isIntegral_algebraMap (x := y) (A := CoordRing T)
  have hx (j : Fin (d+m)) : IsIntegral (CoordRing S) (res T (X j)) := by
    induction j using Fin.addCases with
    | left i =>
      have hi := hbase (res S (X i))
      rwa [p.formula,rename_X] at hi
    | right i =>
      obtain ⟨y,hy⟩ := h i
      apply IsIntegral.of_pow (show 0 < 2 by decide)
      rw [← hy]
      exact hbase y
  intro y
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (equations T) y
  change IsIntegral (CoordRing S) (res T P)
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hc := hbase (res S (C c))
    rwa [p.formula,rename_C] at hc
  | add x y hx hy => rw [map_add]; exact hx.add hy
  | mul_X x i hi => rw [map_mul]; exact hi.mul (hx i)

theorem trdeg_nat (S : Set (Vec K d)) :
    ∃ k : ℕ, trdeg K (CoordRing S) = (k : Cardinal) := by
  exact Cardinal.lt_aleph0.mp trdeg_lt_aleph0

end RDS

