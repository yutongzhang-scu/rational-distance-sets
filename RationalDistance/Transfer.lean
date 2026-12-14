import RationalDistance.DimensionDrop

/-! §5. Constant-coefficient equations over an arbitrary field L. -/
noncomputable section
open Filter Set MvPolynomial
namespace RDS.Ultra
variable {L : Type} [Field L] {d : ℕ}

abbrev Ext (L : Type) := Germ (U : Filter ℕ) L
abbrev quotientL : (ℕ → L) →+* Ext L := Germ.coeRingHom (U : Filter ℕ)
def diag : L →+* Ext L where
  toFun c := quotientL fun _ => c
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def liftPoint (x : ℕ → Vec L d) : Vec (Ext L) d :=
  fun i => quotientL fun j => x j i

lemma lift_surj : Function.Surjective (liftPoint (L := L) (d := d)) := by
  intro x
  have hs : Function.Surjective (quotientL (L := L)) :=
    fun y => Germ.inductionOn y fun a => ⟨a,rfl⟩
  choose a ha using fun i => hs (x i)
  exact ⟨fun j i => a i j, funext ha⟩

lemma eval_lift (x : ℕ → Vec L d) (P : Poly L d) :
    eval₂ diag (liftPoint x) P = quotientL (fun j => eval (x j) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval₂_C,eval_C]; rfl
  | add f g hf hg => simp only [eval₂_add,map_add,hf,hg]; rfl
  | mul_X p i h => simp only [eval₂_mul,map_mul,eval₂_X,eval_X,h]; rfl

theorem transfer_zero (x : ℕ → Vec L d) (P : Poly L d) :
    eval₂ diag (liftPoint x) P = 0 ↔ ∀ᶠ j in U, eval (x j) P = 0 := by
  rw [eval_lift]
  exact Germ.coe_eq (l := (U : Filter ℕ)) (f := fun j => eval (x j) P) (g := fun _ => 0)

theorem transfer_closed (E : Finset (Poly L d)) (P : Poly L d)
    (h : ∀ x : Vec L d, (∀ f ∈ E, eval x f = 0) → eval x P = 0)
    (y : Vec (Ext L) d) (hy : ∀ f ∈ E, eval₂ diag y f = 0) : eval₂ diag y P = 0 := by
  obtain ⟨x,rfl⟩ := lift_surj y
  apply (transfer_zero x P).mpr
  have hh : ∀ᶠ j in U, ∀ f : E, eval (x j) f.val = 0 :=
    eventually_all.mpr fun f => (transfer_zero _ _).mp (hy f f.property)
  exact hh.mono fun j hj => h (x j) fun f hf => hj ⟨f,hf⟩

variable [CharZero L]

def extend : F →+* Ext L where
  toFun := Germ.map (algebraMap ℚ L)
  map_zero' := by change quotientL (fun _ => algebraMap ℚ L 0) = 0; simp; rfl
  map_one' := by change quotientL (fun _ => algebraMap ℚ L 1) = 1; simp; rfl
  map_mul' := by
    intro x y
    induction x using Germ.inductionOn with
    | _ a =>
      induction y using Germ.inductionOn with
      | _ b =>
        change quotientL (fun j => algebraMap ℚ L (a j * b j)) = _
        simp only [map_mul]
        rfl
  map_add' := by
    intro x y
    induction x using Germ.inductionOn with
    | _ a =>
      induction y using Germ.inductionOn with
      | _ b =>
        change quotientL (fun j => algebraMap ℚ L (a j + b j)) = _
        simp only [map_add]
        rfl

/-- Linear disjointness. Rationally independent constants remain independent
even when the coefficients vary with the ultrafilter index. -/
theorem independent {ι : Type} [Fintype ι] (b : ι → L) (hb : LinearIndependent ℚ b)
    (c : ι → F) (h : ∑ i, extend (c i) * diag (b i) = 0) : ∀ i, c i = 0 := by
  choose a ha using fun i => lim_surj (c i)
  have he (i : ι) : extend (c i) * diag (b i) =
      quotientL (fun j => a i j • b i) := by
    rw [← ha i]
    simp only [Algebra.smul_def]
    rfl
  simp_rw [he] at h
  rw [← map_sum] at h
  have hh : ∀ᶠ j in U, (∑ i, a i j • b i) = 0 := by
    have h' : ∀ᶠ j in U, (∑ i, fun j => a i j • b i) j = (0:L) :=
      Germ.coe_eq.mp h
    simpa using h'
  intro i
  rw [← ha]
  apply (lim_eq (a i) 0).mpr
  exact hh.mono fun j hj => Fintype.linearIndependent_iff.mp hb _ hj i

end RDS.Ultra

