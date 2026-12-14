import RationalDistance.Chord

/-! Explicit isotropic rows. The first two rows use opposite choices
of square root on the same coordinate pair. Other rows use coordinate 0. -/
noncomputable section
namespace RDS.Chord
open Matrix Finset
variable {L : Type} [Field L] [CharZero L] {k : ℕ}

def isoRow (a b : Fin k) (z : L) : Vec L k :=
  Pi.single a 1 + Pi.single b z

omit [CharZero L] in
lemma isoDot (a b : Fin k) (z : L) (v : Vec L k) :
    isoRow a b z ⬝ᵥ v = v a + z*v b := by
  simp [isoRow,add_dotProduct]

omit [CharZero L] in
lemma isoNull {a b : Fin k} (hab : a ≠ b) {z : L} (hz : z^2 = -1) :
    isoRow a b z ⬝ᵥ isoRow a b z = 0 := by
  rw [isoDot]
  simp [isoRow,hab,Ne.symm hab,← sq,hz]

theorem isotropic_basis (hk : 2 ≤ k) (z : L) (hz : z^2 = -1) :
    ∃ U : Gram L k, U.det ≠ 0 ∧ ∀ i, U i ⬝ᵥ U i = 0 := by
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  let U : Gram L k := of fun i =>
    if i = a then isoRow a b z else
    if i = b then isoRow a b (-z) else isoRow i a z
  have hu (i) : U i = if i = a then isoRow a b z else
      if i = b then isoRow a b (-z) else isoRow i a z := rfl
  refine ⟨U,?_,?_⟩
  · intro hd
    obtain ⟨v,hv,he⟩ := exists_mulVec_eq_zero_iff.mpr hd
    have he' (i) : U i ⬝ᵥ v = 0 := congrFun he i
    have h1 := he' a
    have h2 := he' b
    simp only [hu, if_true, if_neg hab.symm, isoDot, neg_mul] at h1 h2
    have ha : v a = 0 := by linear_combination (h1 + h2) / 2
    have hb : v b = 0 := by
      have hn : z ≠ 0 := by intro h; simp [h] at hz
      exact (mul_eq_zero.mp (by simpa [ha] using h1 : z * v b = 0)).resolve_left hn
    apply hv
    funext i
    by_cases hia : i = a
    · exact hia.symm ▸ ha
    by_cases hib : i = b
    · exact hib.symm ▸ hb
    simpa [hu,hia,hib,isoDot,ha] using he' i
  intro i
  simp only [hu]
  split
  · exact isoNull hab hz
  next hi =>
    split
    · exact isoNull hab (by rw [neg_sq,hz])
    · exact isoNull hi hz

omit [CharZero L] in
lemma nonzero_row {U : Gram L k} (h : U.det ≠ 0) (i : Fin k) :
    ∃ j, U i j ≠ 0 := by
  by_contra! hz
  apply h
  apply exists_vecMul_eq_zero_iff.mp
  refine ⟨Pi.single i 1,?_,?_⟩
  · intro he
    simpa using congrFun he i
  funext j
  simp [vecMul,hz]

/- A matrix over a local ring with invertible reduction has nonzero
determinant over the fraction field. Each row of the actual derivative
has an extra common nonzero scalar factor. -/
omit [CharZero L] in
theorem leading_term {R E : Type} [CommRing R] [Field E]
    (residue : R →+* L) (incl : R →+* E) (hi : Function.Injective incl)
    (D : Matrix (Fin k) (Fin k) R) (t : E) (ht : t ≠ 0)
    (h : (residue.mapMatrix D).det ≠ 0) : (t • incl.mapMatrix D).det ≠ 0 := by
  rw [det_smul, ← RingHom.map_det]
  apply mul_ne_zero (pow_ne_zero _ ht)
  intro he
  have hzero : D.det = 0 := hi (he.trans (map_zero incl).symm)
  exact h (by rw [← RingHom.map_det,hzero,map_zero])

end RDS.Chord



