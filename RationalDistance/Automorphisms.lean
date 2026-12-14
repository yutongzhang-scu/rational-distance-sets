import RationalDistance.CurveInputs

/-! §4. A replacement for counting branch values. Bound the number
of independent coordinate sign changes by their action on a smooth
projective model. No finite generation of a Mordell-Weil group is needed. -/
noncomputable section
namespace RDS
open Set
variable {K : Type} [Field K] {d r : ℕ}

structure Involutions (X : Type) (r : ℕ) where
  act : Fin r → X → X
  faithful : Function.Injective act
  twice : ∀ i x, act i (act i x) = x
  commute : ∀ i j x, act i (act j x) = act j (act i x)

theorem sign_involutions {S : Set (Vec K d)} (h : SignFamily S r) :
    ∃ T : Involutions S r, ∃ e : Fin r → Fin d → Bool,
      ∀ i x, (T.act i x).val = signMove (e i) x.val := by
  obtain ⟨e,hp,hd⟩ := h
  let f : Fin r → S → S := fun i x => ⟨_,hp i _ x.property⟩
  have hf : Function.Injective f := by
    intro i j he
    by_contra hn
    obtain ⟨x,hx,hne⟩ := hd i j hn
    exact hne (congrArg Subtype.val (congrFun he ⟨x,hx⟩))
  refine ⟨⟨f,hf,?_,?_⟩,e,fun _ _ => rfl⟩
  · intro i x
    ext j
    simp [f,signMove]
    split <;> simp
  intro i j x
  ext l
  simp only [f,signMove]
  split <;> split <;> simp

/-- Classical facts about automorphisms of a smooth projective conic
over an algebraically closed field of characteristic zero. A nonidentity
involution has two fixed points. A stabilizer acts on the tangent line
and the tangent character separates finite-order elements in the
commuting family. -/
structure ConicAction (r : ℕ) where
  X : Type
  T : Involutions X r
  fixed : ∀ i, T.act i ≠ id → ∃ a b : X,
    ∀ x, T.act i x = x ↔ x = a ∨ x = b
  tangent : ∀ a b : X, ∃ χ : Fin r → Bool, ∀ i j, T.act i a = b →
    T.act j a = b → χ i = χ j → i = j

theorem ConicAction.bound (C : ConicAction r) : r ≤ 4 := by
  classical
  by_cases h : ∀ i, C.T.act i = id
  · have hi : Function.Injective (fun _ : Fin r => ()) :=
      fun i j _ => C.T.faithful ((h i).trans (h j).symm)
    have := Fintype.card_le_of_injective _ hi
    simp at this
    omega
  push_neg at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨a,b,hfix⟩ := C.fixed i hi
  have ha := (hfix a).mpr (Or.inl rfl)
  have hperm (j) : C.T.act j a = a ∨ C.T.act j a = b :=
    (hfix _).mp (by rw [C.T.commute,ha])
  obtain ⟨χ,hχ⟩ := C.tangent a a
  obtain ⟨ψ,hψ⟩ := C.tangent a b
  let code : Fin r → Bool × Bool := fun j =>
    if C.T.act j a = a then (true,χ j) else (false,ψ j)
  have hinj : Function.Injective code := by
    intro j l he
    by_cases hj : C.T.act j a = a <;> by_cases hl : C.T.act l a = a
    · exact hχ j l hj hl (by simpa [code,hj,hl] using he)
    · simp [code,hj,hl] at he
    · simp [code,hj,hl] at he
    exact hψ j l ((hperm j).resolve_left hj) ((hperm l).resolve_left hl)
      (by simpa [code,hj,hl] using he)
  simpa using Fintype.card_le_of_injective _ hinj

/-- On a genus-one curve an involution is a translation or the
composition of inversion with a translation. Multiplication by two
on a geometric elliptic curve has fibers of cardinality four. -/
structure EllipticAction (r : ℕ) where
  X : Type
  [group : AddCommGroup X]
  T : Involutions X r
  sign : Fin r → Bool
  affine : ∀ i x, T.act i x = T.act i 0 + (if sign i then -x else x)
  torsion : ∀ a : X, Nonempty ({x : X // x+x = a} ↪ Fin 4)

attribute [instance] EllipticAction.group

theorem EllipticAction.bound (C : EllipticAction r) :
    Nonempty (Fin r ↪ (Bool × Fin 4)) := by
  classical
  let p := fun i => C.T.act i 0
  have doubles (i j) (he : C.sign i = C.sign j) : p i + p i = p j + p j := by
    cases hi : C.sign i with
    | false =>
      have hz (l : Fin r) (hl : C.sign l = false) : p l + p l = 0 := by
        have H := C.T.twice l 0
        rw [C.affine,hl] at H
        exact H
      rw [hz i hi,hz j (he.symm.trans hi)]
    | true =>
      have h := C.T.commute i j 0
      rw [C.affine i, C.affine j (C.T.act i 0),hi,he.symm.trans hi] at h
      change p i + -p j = p j + -p i at h
      calc
        _ = (p i + -p j) + (p i + p j) := by abel
        _ = _ := by rw [h]; abel
  have fibers (b : Bool) : ∃ x : C.X, ∀ i, C.sign i = b → p i + p i = x := by
    by_cases hb : ∃ j, C.sign j = b
    · obtain ⟨j,hj⟩ := hb
      exact ⟨_,fun i hi => doubles i j (hi.trans hj.symm)⟩
    exact ⟨0,fun i hi => False.elim (hb ⟨i,hi⟩)⟩
  choose x hx using fibers
  let e := fun b => Classical.choice (C.torsion (x b))
  let code (b : Bool) (i : Fin r) (h : C.sign i = b) := e b ⟨p i,hx b i h⟩
  refine ⟨⟨fun i => (C.sign i,code _ i rfl),?_⟩⟩
  intro i j h
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  have hv : code (C.sign i) j h1.symm = code (C.sign j) j rfl := by
    have aux : ∀ b (hb : C.sign j = b), code b j hb = code (C.sign j) j rfl := by
      rintro _ rfl
      rfl
    exact aux _ h1.symm
  have hp : p i = p j := congrArg Subtype.val ((e _).injective (h2.trans hv.symm))
  apply C.T.faithful
  funext y
  rw [C.affine i,C.affine j,h1]
  exact congrArg (· + _) hp

end RDS



