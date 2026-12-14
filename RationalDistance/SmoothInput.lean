import RationalDistance.SmoothGerms

/-! Smooth formal coordinates. Only closure of restricted power series
under polynomial operations and simple-root lifting are needed. -/
noncomputable section
namespace RDS.Chord
open Matrix Finset
variable {K L : Type} [Field K] [Field L] [Algebra K L] {d k : ℕ}

/-- A smooth chart with parameters t*y. The ring of restricted series
specializes to polynomials on the parameter space. Simple roots lift.
The analytic predicate can be interpreted by restricted series in y
over L[[t]]. -/
structure SmoothCoordinates (I : Ideal (Poly K d)) (p : Vec K d)
    (v : Vec L k → Vec L d) where
  R : Type
  [ring : CommRing R]
  E : Type
  [field : Field E]
  [char : CharZero E]
  lift : L →+* R
  res : R →+* L
  retract : ∀ z, res (lift z) = z
  incl : R →+* E
  injective : Function.Injective incl
  t : E
  nonzero : t ≠ 0
  series : Vec R k → Vec R d
  expansion : ∀ y, res ∘ series y = v (res ∘ y)
  atPoint : ∀ y, let e := incl.comp (lift.comp (algebraMap K L))
    Specializes I p e (e ∘ p + t • (incl ∘ series y))
  analytic : Subalgebra R (Vec R k → R)
  coordinate : ∀ i, (fun y => series y i) ∈ analytic
  simple : ∀ g ∈ analytic, ∀ (q : Vec L k → L), (∀ y, res (g y) = q (res ∘ y)) →
    ∀ (x : Vec L k), q x = 0 → ∀ (i : Fin k) (a : L), a ≠ 0 →
      (∃ r : Polynomial L, ∀ s, q (x + Pi.single i s) = s*a + s^2*r.eval s) →
      ∃ y, res ∘ y = x ∧ g y = 0

attribute [instance] SmoothCoordinates.ring SmoothCoordinates.field SmoothCoordinates.char

variable {I : Ideal (Poly K d)} {p : Vec K d} {v : Vec L k → Vec L d}
    (C : SmoothCoordinates I p v)

theorem SmoothCoordinates.analytic_quad (H : Gram L d) :
    (fun y => gramValue (H.map C.lift) (C.series y)) ∈ C.analytic := by
  have e : (fun y => gramValue (H.map C.lift) (C.series y)) =
      ∑ i, (fun y => C.series y i) * ∑ j,
        algebraMap C.R (Vec C.R k → C.R) (C.lift (H i j)) * (fun y => C.series y j) := by
    funext y
    simp [gramValue,dotProduct,mulVec,Finset.sum_apply,Pi.algebraMap_apply]
  rw [e]
  exact C.analytic.sum_mem fun i _ => C.analytic.mul_mem (C.coordinate i)
    (C.analytic.sum_mem fun j _ => C.analytic.mul_mem (C.analytic.algebraMap_mem _) (C.coordinate j))

def SmoothCoordinates.params : Parameters L k d v where
  R := C.R
  E := C.E
  lift := C.lift
  res := C.res
  retract := C.retract
  incl := C.incl
  injective := C.injective
  t := C.t
  tne := C.nonzero
  series := C.series
  expansion := C.expansion
  hensel := by
    rintro H x hx ⟨i,a,b,ha,he⟩
    refine C.simple _ (C.analytic_quad H) (fun z => quad H (v z)) ?_ x hx i a ha
      ⟨Polynomial.C b,fun s => by simpa only [Polynomial.eval_C] using he s⟩
    intro y
    rw [map_gram,show (H.map C.lift).map C.res = H from Matrix.ext (fun _ _ => C.retract _),
      C.expansion]
    rfl

def FormalCoordinates (K L : Type) [Field K] [Field L] [Algebra K L] : Prop :=
  ∀ (d k : ℕ) (I : Ideal (Poly K d)) (p : Vec K d), I.IsPrime →
    Algebra.trdeg K (Poly K d ⧸ I) = (k : Cardinal) →
    ∀ (S : SmoothAt I p k) (b : Module.Basis (Fin k) K (Vec K k)) (c : Fin k → L),
      (∀ i, c i ≠ 0) → Nonempty (SmoothCoordinates I p
        (sumDir (fun i => c i • (algebraMap K L ∘ S.T (b i)))))

theorem FormalCoordinates.formal (h : FormalCoordinates K L) : FormalSmooth K L := by
  intro n r I x hi hd S b c hc
  obtain ⟨P⟩ := h n r I x hi hd S b c hc
  exact ⟨P.params,P.atPoint⟩

end RDS.Chord
