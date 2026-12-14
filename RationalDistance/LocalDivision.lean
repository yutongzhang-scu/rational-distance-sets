import RationalDistance.CurveInputs
namespace RDS
open MvPolynomial
variable {K : Type} [Field K] {d : ℕ} {S : Set (Vec K d)}

/-- Comparability of two principal ideals in the local ring, with
denominators cleared on the affine chart. -/
def LocalDivision (S : Set (Vec K d)) : Prop :=
  ∀ x ∈ S, ∀ A B : Poly K d,
    (∃ C D, eval x D ≠ 0 ∧ Vanishes S (A*D-B*C)) ∨
    (∃ C D, eval x D ≠ 0 ∧ Vanishes S (B*D-A*C))

theorem LocalDivision.square (h : LocalDivision S) (hp : PrimeEquations S)
    (P : Poly K d) (hg : GenericSquare S P) : LocallySquare S P := by
  obtain ⟨A,B,hb,he⟩ := hg
  intro x hx
  have cancel (Q : Poly K d) (hq : Vanishes S (B^2 * Q)) : Vanishes S Q := by
    apply (hp.2 _ _ hq).resolve_left
    rw [pow_two]
    exact fun h0 => (hp.2 _ _ h0).elim hb hb
  rcases h x hx A B with ⟨C,D,hd,hh⟩ | ⟨C,D,hd,hh⟩
  · refine ⟨C,D,hd,cancel _ ?_⟩
    intro y hy
    have e := he y hy
    have f := hh y hy
    simp only [map_sub,map_mul,map_pow] at e f ⊢
    linear_combination eval y D ^ 2 * e -
      (eval y A * eval y D + eval y B * eval y C) * f
  · have hu : Vanishes S (D^2-P*C^2) := by
      apply cancel
      intro y hy
      have e := he y hy
      have f := hh y hy
      simp only [map_sub,map_mul,map_pow] at e f ⊢
      linear_combination eval y C ^ 2 * e +
        (eval y B * eval y D + eval y A * eval y C) * f
    refine ⟨D,C,?_,hu⟩
    intro hc
    have hz := hu x hx
    simp [hc,hd] at hz

end RDS
