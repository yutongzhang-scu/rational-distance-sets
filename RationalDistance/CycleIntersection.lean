import RationalDistance.CycleSeries
import RationalDistance.LocalOdd

/-! The same components are used both for testing the Jacobian on arcs and
for computing orders on a general member. No intersection number or
positivity hypothesis for the odd part is used. -/
noncomputable section
namespace RDS.Birational
open Filter Matrix Chord
variable {L R A E B : Type} [Field L] [Field R] [Algebra L R] [Field E]
    {k n : ℕ} {Y : Model L R k} {U : GeneralTuples A}
    {C : Cycles Y U n} {H : Y.Point → A → L}

structure LocalChart (E : Type) [Field E] (k n : ℕ) where
  O : Type
  [ring : CommRing O]
  ev : O →+* E
  diff : Fin k → O → E
  leibniz : ∀ j x y, diff j (x*y) = diff j x * ev y + ev x * diff j y
  unit : Oˣ
  factor : Fin n → O

attribute [instance] LocalChart.ring

def LocalChart.eqn (P : LocalChart E k n) (w : Fin n → ℕ) := ∏ i, P.factor i ^ w i

def LocalChart.germ (P : LocalChart E k n) (m : Fin n → ℕ) : LocalFactors E k where
  R := P.O
  ev := P.ev
  diff := P.diff
  leibniz := P.leibniz
  n := n
  f := P.factor
  m := m
  u := P.unit

/-- Fiber dimension, openness of étale maps and the local complete
intersection length formula, stated for every effective combination.
The arguments in B index extension-valued parameter points. -/
structure Products (D : Restrictions C H) (I : Incidences C)
    (P : B → LocalChart E k n) where
  etale : (Fin n → ℕ) → (Fin k → B) → Prop
  jacobian : ∀ w a, (∀ i, (P (a i)).ev ((P (a i)).eqn w) = 0) →
    (Matrix.of fun i j => (P (a i)).diff j ((P (a i)).eqn w)).det ≠ 0 → etale w a
  dominant : (Fin n → ℕ) → Prop
  openImage : ∀ w a, etale w a → dominant w
  proper : (Fin n → ℕ) → (Fin k → A) → Prop
  length : (Fin n → ℕ) → (Fin k → A) → ℕ
  generic : ∀ w, dominant w → I.dim w k ≤ k*k →
    ∀ᶠ a in U.generic k, proper w a ∧ 0 < length w a
  lci : ∀ w a, proper w a →
    (∀ i, Y.Effective (C.cycle w (a i)) ∧ Y.Equivalent (C.cycle w (a i)) (D.reference w)) →
    Y.top (D.reference w) = (length w a : ℤ)

variable {D : Restrictions C H} {I : Incidences C}
    {P : B → LocalChart E k n}

theorem Products.positive (M : Products D I P) (h : Avoid (Y := Y) U H)
    (w : Fin n → ℕ) (hd : M.dominant w) (hk : 0 < k) : 0 < Y.top (D.reference w) := by
  have hdim := I.dimension w k (k-1) fun x => I.proper w x ((D.member h w).proper x)
  have hh : I.dim w k ≤ k*k := by
    apply hdim.trans
    rw [Nat.mul_sub,mul_one]
    have := Nat.mul_le_mul_left k (show 1 ≤ k by omega)
    omega
  letI := U.proper k
  obtain ⟨a,⟨ha,hl⟩,he⟩ := ((M.generic w hd hh).and
    (U.each (fun x => Y.Effective (C.cycle w x) ∧ Y.Equivalent (C.cycle w x) (D.reference w))
      (D.equivalent w) k)).exists
  rw [M.lci w a ha he]
  exact_mod_cast hl

theorem Products.odd_etale (M : Products D I P) (m : Fin n → ℕ) (a : Fin k → B)
    (hz : ∀ i, (P (a i)).ev ((P (a i)).germ m).full = 0)
    (hd : (Matrix.of fun i j => (P (a i)).diff j ((P (a i)).germ m).full).det ≠ 0) :
    M.etale (oddWeights m) a := by
  let Q (i) := (P (a i)).germ m
  let c (i) := (Q i).ev ((Q i).u.val * (Q i).half ^ 2)
  have ht (i) : (Q i).ev (Q i).oddPart = 0 ∧
      ∀ j, (Q i).diff j (Q i).full = c i * (Q i).diff j (Q i).oddPart := by
    obtain ⟨j,hj⟩ := nonzero_row hd i
    exact (Q i).transverse (hz i) ⟨j,hj⟩
  apply M.jacobian (oddWeights m) a (fun i => (ht i).1)
  have he : (Matrix.of fun i j => (P (a i)).diff j ((P (a i)).germ m).full) =
      diagonal c * (Matrix.of fun i j => (Q i).diff j (Q i).oddPart) := by
    ext i j
    rw [diagonal_mul]
    exact (ht i).2 j
  rw [he,det_mul] at hd
  exact right_ne_zero_of_mul hd

variable [CharZero L] {J : JetChart L k} [CharZero J.E]
    {W : Vec J.R k → LocalChart J.E k n}

theorem Products.odd_big (M : Products D I W) (m : Fin n → ℕ)
    (h : Avoid (Y := Y) U H) (p : Y.Positivity) (hk : 2 ≤ k) (z : L) (hz : z^2 = -1)
    (val : ∀ b, J.original b = (W b).ev ((W b).germ m).full)
    (jac : ∀ b j, J.jac b j = (W b).diff j ((W b).germ m).full) :
    Y.Big (D.reference (oddWeights m)) := by
  obtain ⟨a,ha,hd⟩ := transverse_arcs J hk z hz
  apply p.nef_big _ (D.effective _) ((D.member h (oddWeights m)).nef p)
  apply M.positive h _ _ (by omega)
  apply M.openImage _ a
  apply M.odd_etale m a (fun i => (val _).symm.trans (ha i))
  have he : (Matrix.of fun i => J.jac (a i)) =
      Matrix.of fun i j => (W (a i)).diff j ((W (a i)).germ m).full := by
    ext i j
    exact jac _ _
  rwa [← he]

end RDS.Birational
