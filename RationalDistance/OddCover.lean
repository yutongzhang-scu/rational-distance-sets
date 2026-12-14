import RationalDistance.Discrepancy

namespace RDS.Birational.Model
open Filter
variable {L R A : Type} [Field L] [Field R] [Algebra L R] {k : ℕ}
    {Y : Model L R k} {U : GeneralTuples A} (S : Series Y U)

theorem odd_cover (p : Y.Positivity) (I : IncidenceBound S) (hk : 0 < k)
    (hb : Y.Big S.ref) (f : A → R)
    (ho : ∀ᶠ a in U.generic 1, ∀ v, Y.log v = 1 →
      0 < S.D (a 0) v → Odd (Y.ord v (f (a 0)))) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ a in U.generic m, ∀ (E : Type) [Field E] [Algebra L E]
      (φ : R →ₐ[L] E) (_ : Y.Extension φ),
      (∀ i, ∃ z, φ (f (a i)) = z ^ 2) → Canonical.FieldGT L E := by
  filter_upwards [proposition_2_1 S p I hk hb] with m hm
  have hall : ∀ᶠ a in U.generic m, ∀ i : Fin m, ∀ v, Y.log v = 1 →
      0 < S.D (a i) v → Odd (Y.ord v (f (a i))) := by
    rw [eventually_all]
    intro i
    let j : Fin 1 ↪ Fin m := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
    exact (U.subtuple j).eventually ho
  filter_upwards [hm,hall] with a ha hodd
  intro E _ _ φ Z hz
  apply ha E φ Z
  intro w hlog i hi
  obtain ⟨z,hz⟩ := hz i
  obtain ⟨t,ht⟩ := hodd i _ hlog hi
  have h := Z.pull w (f (a i))
  rw [hz,Z.power,ht] at h
  have hp := Z.pos w
  by_contra hn
  have he : Z.e w = 1 := by omega
  rw [he] at h
  norm_num at h
  omega

end RDS.Birational.Model
