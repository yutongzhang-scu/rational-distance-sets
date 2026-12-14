import RationalDistance.CoordinateRing

/-! A quadratic step over an affine set. A new square root doubles the
coordinate ring over the old one even at zeros, when the radicand has no
square root in the fraction field. The rational projection here is onto
the chosen set, not onto the entire closure. -/
noncomputable section
open Set MvPolynomial Algebra
namespace RDS
variable {K : Type} [Field K] {d : ℕ}

def drop (z : Vec K (d+1)) : Vec K d := fun i => z i.castSucc
def joinLast (x : Vec K d) (t : K) : Vec K (d+1) := Fin.snoc x t

omit [Field K] in
@[simp] lemma drop_join (x : Vec K d) (t : K) : drop (joinLast x t) = x :=
  Fin.init_snoc (α := fun _ : Fin (d+1) => K) t x
omit [Field K] in
@[simp] lemma last_join (x : Vec K d) (t : K) : joinLast x t (Fin.last _) = t :=
  Fin.snoc_last (α := fun _ : Fin (d+1) => K) t x

def adj (S : Set (Vec K d)) (P : Poly K d) : Set (Vec K (d+1)) :=
  {z | drop z ∈ S ∧ eval (drop z) P = z (Fin.last d)^2}

def back (P : Poly K d) : Poly K (d+1) := rename Fin.castSucc P

@[simp] lemma eval_back (P : Poly K d) (z : Vec K (d+1)) :
    eval z (back P) = eval (drop z) P := eval_rename _ _ _

def SplitOn (S : Set (Vec K d)) (P : Poly K d) : Prop :=
  ∀ x ∈ S, ∃ t, eval x P = t^2

lemma drop_adj {S : Set (Vec K d)} {P : Poly K d} (h : SplitOn S P) :
    drop '' adj S P = S := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact hz.1
  intro hx
  obtain ⟨t,ht⟩ := h x hx
  exact ⟨joinLast x t,by simp [adj,hx,ht],drop_join _ _⟩

/-- A polynomial fraction A/B with nonzero denominator in the coordinate
ring squares to P. -/
def GenericSquare (S : Set (Vec K d)) (P : Poly K d) : Prop :=
  ∃ A B : Poly K d, ¬ Vanishes S B ∧ Vanishes S (A^2-P*B^2)

lemma generic_zero {S : Set (Vec K d)} {P : Poly K d} (hp : PrimeEquations S)
    (hz : Vanishes S P) : GenericSquare S P :=
  ⟨0,1,hp.1,by intro x hx; simp [hz x hx]⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 120000 in
lemma dimension_adj {S : Set (Vec K d)} {P : Poly K d}
    (hd : AlgebraicDimensionLEOne S) {T : Set (Vec K (d+1))} (ht : T ⊆ adj S P)
    (hp : PrimeEquations T) : AlgebraicDimensionLEOne T := by
  letI := hp.isPrime
  let f := (res T).comp (rename (R := K) (Fin.castSucc (n := d)))
  let A := f.range
  have hfrom : trdeg K A ≤ 1 := by
    have hI (p : Poly K d) (h : p ∈ equations S) : f.rangeRestrict p = 0 := by
      apply Subtype.ext
      apply res_zero.mpr
      intro z hz
      change eval z (back p) = 0
      rw [eval_back]
      exact h _ (ht hz).1
    let g := Ideal.Quotient.liftₐ (equations S) f.rangeRestrict hI
    have hg : Function.Surjective g := by
      intro b
      obtain ⟨a,rfl⟩ := f.rangeRestrict_surjective b
      exact ⟨res S a,rfl⟩
    exact (trdeg_le_of_surjective g hg).trans ((dimension_iff_trdeg S).mp hd)
  have isInt (p : Poly K d) : IsIntegral A (res T (back p)) := by
    exact isIntegral_algebraMap (x := f.rangeRestrict p) (A := CoordRing T)
  have hX (i : Fin (d+1)) : IsIntegral A (res T (X i)) := by
    cases i using Fin.lastCases with
    | cast j => simpa [back] using isInt (X j)
    | last =>
      apply IsIntegral.of_pow (n := 2) (by decide)
      rw [← map_pow,show res T (X (Fin.last d)^2) = res T (back P) from
        res_eq.mpr (by intro z hz; simp only [map_pow,eval_X,eval_back]; exact (ht hz).2.symm)]
      exact isInt P
  letI : Algebra.IsIntegral A (CoordRing T) := by
    constructor
    intro b
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (equations T) b
    change IsIntegral A (res T p)
    induction p using MvPolynomial.induction_on with
    | C a => simpa [back] using isInt (C a)
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul]; exact hp.mul (hX i)
  letI : Algebra.IsAlgebraic A (CoordRing T) := Algebra.IsIntegral.isAlgebraic
  letI : FaithfulSMul K A := (faithfulSMul_iff_algebraMap_injective K A).mpr (algebraMap K A).injective
  rw [dimension_iff_trdeg,← trdeg_add_eq K A (A := CoordRing T), trdeg_eq_zero (R := A),add_zero]
  exact hfrom

end RDS
