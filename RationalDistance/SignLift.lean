import RationalDistance.Automorphisms
import Mathlib.RingTheory.Localization.FractionRing

noncomputable section
namespace RDS
open MvPolynomial
variable {K : Type} [Field K] {d r : ℕ} {S : Set (Vec K d)}

structure AlgebraSigns (K B : Type) [Field K] [CommRing B] [Algebra K B] (r : ℕ) where
  act : Fin r → B ≃ₐ[K] B
  faithful : Function.Injective act
  twice : ∀ i x, act i (act i x) = x
  commute : ∀ i j x, act i (act j x) = act j (act i x)

theorem coordinate_signs (h : SignFamily S r) :
    Nonempty (AlgebraSigns K (Poly K d ⧸ equations S) r) := by
  obtain ⟨e,hs,hd⟩ := h
  let B := Poly K d ⧸ equations S
  let q := Ideal.Quotient.mkₐ K (equations S)
  let f : Fin r → Poly K d →ₐ[K] Poly K d :=
    fun i => bind₁ (fun j => if e i j then -X j else X j)
  have ev (i) (p : Poly K d) (x : Vec K d) :
      eval x (f i p) = eval (signMove (e i) x) p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [f]
    | add p t hp ht => simp [hp,ht]
    | mul_X p j hp =>
      rw [map_mul,map_mul,hp,map_mul]
      cases he : e i j <;> simp [f,signMove,he]
  have well (i) : ∀ p ∈ equations S, (q.comp (f i)) p = 0 := by
    intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro x hx
    change eval x (f i p) = 0
    rw [ev]
    exact hp _ (hs i x hx)
  let t : Fin r → B →ₐ[K] B := fun i => Ideal.Quotient.liftₐ _ _ (well i)
  have twice (i) (x : B) : t i (t i x) = x := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    change q (f i (f i p)) = q p
    apply Ideal.Quotient.eq.mpr
    intro y _
    have hy : signMove (e i) (signMove (e i) y) = y := by
      funext j
      cases he : e i j <;> simp [signMove,he]
    rw [map_sub,ev,ev,hy,sub_self]
  have inv (i) : (t i).comp (t i) = AlgHom.id K B := AlgHom.ext (twice i)
  refine ⟨⟨fun i => AlgEquiv.ofAlgHom (t i) (t i) (inv i) (inv i),?_,twice,?_⟩⟩
  · intro i j hij
    by_contra hn
    obtain ⟨x,hx,ne⟩ := hd i j hn
    apply ne
    funext l
    have he : q (f i (X l)) = q (f j (X l)) :=
      congrArg (fun a : B ≃ₐ[K] B => a (q (X l))) hij
    have hz := Ideal.Quotient.eq.mp he x hx
    rw [map_sub,ev,ev,eval_X,eval_X] at hz
    exact sub_eq_zero.mp hz
  · intro i j x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    change q (f i (f j p)) = q (f j (f i p))
    apply Ideal.Quotient.eq.mpr
    intro y _
    rw [map_sub,ev,ev,ev,ev,sub_eq_zero]
    have hy : signMove (e j) (signMove (e i) y) = signMove (e i) (signMove (e j) y) := by
      funext l
      cases hi : e i l <;> cases hj : e j l <;> simp [signMove,hi,hj]
    rw [hy]

theorem AlgebraSigns.extend {B F : Type} [CommRing B] [IsDomain B] [Field F]
    [Algebra K B] [Algebra K F] [Algebra B F] [IsScalarTower K B F] [IsFractionRing B F]
    (T : AlgebraSigns K B r) : Nonempty (AlgebraSigns K F r) := by
  let f : Fin r → F ≃ₐ[K] F := fun i => IsFractionRing.algEquivOfAlgEquiv (T.act i)
  have hf (i) (b : B) : f i (algebraMap B F b) = algebraMap B F (T.act i b) :=
    IsFractionRing.algEquivOfAlgEquiv_algebraMap _ _
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro i j h
    apply T.faithful
    ext b
    apply IsFractionRing.injective B F
    rw [← hf,← hf,h]
  · intro i x
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (A := B) x
    simp only [map_div₀,hf,T.twice]
  · intro i j x
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (A := B) x
    simp only [map_div₀,hf,T.commute i j]

end RDS
