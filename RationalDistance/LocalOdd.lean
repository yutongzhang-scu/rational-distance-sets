import RationalDistance.Arcs

noncomputable section
namespace RDS.Chord

structure LocalFactors (E : Type) [Field E] (k : ℕ) where
  R : Type
  [ring : CommRing R]
  ev : R →+* E
  diff : Fin k → R → E
  leibniz : ∀ j x y, diff j (x*y) = diff j x * ev y + ev x * diff j y
  n : ℕ
  f : Fin n → R
  m : Fin n → ℕ
  u : Rˣ

attribute [instance] LocalFactors.ring
namespace LocalFactors
variable {E : Type} [Field E] {k : ℕ} (P : LocalFactors E k)

def full : P.R := P.u.val * ∏ i, P.f i ^ P.m i
def half : P.R := ∏ i, P.f i ^ (P.m i / 2)
def oddPart : P.R := ∏ i, P.f i ^ (P.m i % 2)

theorem split_eq : P.full = P.u.val * P.half ^ 2 * P.oddPart := by
  unfold full half oddPart
  rw [mul_assoc,← Finset.prod_pow,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_mul,← pow_add]
  congr 1
  omega

theorem transverse (hz : P.ev P.full = 0) (hn : ∃ j, P.diff j P.full ≠ 0) :
    P.ev P.oddPart = 0 ∧ ∀ j, P.diff j P.full =
      P.ev (P.u.val * P.half ^ 2) * P.diff j P.oddPart := by
  have hs : P.ev P.half ≠ 0 := by
    intro he
    obtain ⟨j,hj⟩ := hn
    apply hj
    simp only [P.split_eq,pow_two,P.leibniz,map_mul,he]
    ring
  rw [P.split_eq,map_mul] at hz
  have hu : P.ev P.u.val ≠ 0 := (P.u.isUnit.map P.ev).ne_zero
  have hg := (mul_eq_zero.mp hz).resolve_left (by rw [map_mul,map_pow]; exact mul_ne_zero hu (pow_ne_zero _ hs))
  refine ⟨hg,fun j => ?_⟩
  rw [P.split_eq,P.leibniz,hg,mul_zero,zero_add]

end LocalFactors
end RDS.Chord
