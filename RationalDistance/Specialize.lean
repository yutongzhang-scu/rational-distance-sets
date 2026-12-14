import RationalDistance.Charts
import RationalDistance.Ultra

/-! §5. A single lift of all coefficients fixes the degree bounds before
specialization. No uniformity in the varying input sets is presumed. -/
noncomputable section
open Filter Polynomial Set
namespace RDS
namespace Chart
variable {K L : Type} [CommRing K] [CommRing L] {d : ℕ}

def baseChange (f : K →+* L) (C : Chart K d) : Chart L d :=
  ⟨C.cubic, f C.a, f C.b, C.den.map f, fun i => (C.left i).map f,
    fun i => (C.right i).map f⟩

lemma baseChange_surjective {f : K →+* L} (h : Function.Surjective f) :
    Function.Surjective (baseChange (d := d) f) := by
  rintro ⟨t,a,b,q,l,r⟩
  obtain ⟨a,rfl⟩ := h a
  obtain ⟨b,rfl⟩ := h b
  obtain ⟨q,rfl⟩ := Polynomial.map_surjective f h q
  choose l hl using fun i => Polynomial.map_surjective f h (l i)
  choose r hr using fun i => Polynomial.map_surjective f h (r i)
  exact ⟨⟨t,a,b,q,l,r⟩,by simp [baseChange,funext hl,funext hr]⟩
end Chart

/-- The arithmetic input used from Mazur. Only nonsingular short cubics over
the rationals enter. The point at infinity is not counted. -/
def Mazur17 : Prop :=
  ∀ a b : ℚ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    ∀ p : Fin 17 → ℚ × ℚ, Function.Injective p →
    (∀ i, (p i).2 ^ 2 = (p i).1 ^ 3 + a * (p i).1 + b) →
    {z : ℚ × ℚ | z.2 ^ 2 = z.1 ^ 3 + a * z.1 + b}.Infinite

namespace Ultra
abbrev Seq := ℕ → ℚ
abbrev atIndex (j : ℕ) : Seq →+* ℚ := Pi.evalRingHom (fun _ : ℕ => ℚ) j
variable {d : ℕ}

def pair (p : ℕ → ℚ × ℚ) : F × F :=
  (lim fun j => (p j).1, lim fun j => (p j).2)

lemma pair_surj : Function.Surjective pair := by
  rintro ⟨x,y⟩
  obtain ⟨a,rfl⟩ := lim_surj x
  obtain ⟨b,rfl⟩ := lim_surj y
  exact ⟨fun j => (a j,b j),rfl⟩

lemma pair_eq (p q : ℕ → ℚ × ℚ) : pair p = pair q ↔ ∀ᶠ j in U, p j = q j := by
  simp only [pair,Prod.ext_iff,lim_eq,eventually_and]

lemma eval_seq (P : Seq[X]) (a : Seq) :
    (P.map lim).eval (lim a) = lim fun j => (P.map (atIndex j)).eval (a j) := by
  rw [eval_map,eval₂_at_apply]
  congr 1
  funext j
  change atIndex j (P.eval a) = (P.map (atIndex j)).eval (atIndex j a)
  rw [eval_map,eval₂_at_apply]

abbrev up (C : Chart Seq d) := C.baseChange lim
abbrev down (C : Chart Seq d) (j : ℕ) := C.baseChange (atIndex j)

variable (C : Chart Seq d)

lemma transfer_smooth : (up C).smooth ↔ ∀ᶠ j in U, (down C j).smooth := by
  unfold Chart.smooth
  rw [Ultrafilter.eventually_imp]
  have hconst : (∀ᶠ j in U, (down C j).cubic = true) ↔ (up C).cubic = true :=
    eventually_const (p := C.cubic = true)
  rw [hconst]
  have h : (4 : F) * (up C).a ^ 3 + 27 * (up C).b ^ 2 =
      lim (fun j => 4 * (down C j).a ^ 3 + 27 * (down C j).b ^ 2) := by
    change _ = lim (4 * C.a ^ 3 + 27 * C.b ^ 2)
    simp only [map_add,map_mul,map_pow,map_ofNat]
    rfl
  rw [h]
  exact imp_congr_right fun _ => lim_ne _ 0

lemma transfer_domain (p : ℕ → ℚ × ℚ) :
    pair p ∈ (up C).domain ↔ ∀ᶠ j in U, p j ∈ (down C j).domain := by
  simp only [Chart.domain,Chart.source,Set.mem_setOf_eq,up,down,Chart.baseChange,pair,
    eventually_and,eval_seq]
  refine and_congr ?_ (lim_ne _ 0)
  cases C.cubic with
  | false =>
    simp only [Bool.false_eq_true,if_false]
    exact lim_eq _ 0
  | true =>
    simp only [if_true]
    exact lim_eq (fun j => (p j).2 ^ 2)
      (fun j => (p j).1 ^ 3 + C.a j * (p j).1 + C.b j)

lemma transfer_value (p : ℕ → ℚ × ℚ) :
    (up C).value (pair p) = vec (fun j => (down C j).value (p j)) := by
  funext i
  simp only [Chart.value,up,down,Chart.baseChange,pair,eval_seq,vec]
  rfl

lemma transfer_points (x : ℕ → Vec ℚ d) :
    vec x ∈ (up C).points ↔ ∀ᶠ j in U, x j ∈ (down C j).points := by
  simp only [Chart.points,mem_image]
  rw [pair_surj.exists, Filter.skolem]
  exact exists_congr fun p => by
    rw [transfer_domain, transfer_value, vec_eq, eventually_and]

lemma transfer_varying :
    (up C).varying ↔ ∀ᶠ j in U, (down C j).varying := by
  unfold Chart.varying
  rw [pair_surj.exists,Filter.skolem]
  refine exists_congr fun p => ?_
  rw [transfer_domain,eventually_and,pair_surj.exists,Filter.skolem]
  refine and_congr_right fun _ => exists_congr fun q => ?_
  rw [transfer_domain,transfer_value,transfer_value,vec_ne,eventually_and]

lemma transfer_infinite (maz : Mazur17) (hg : (up C).good) :
    ∀ᶠ j in U, (down C j).domain.Infinite := by
  have hinf := hg.2.2
  let e := Set.Infinite.natEmbedding _ hinf
  choose p hp using fun i : Fin 17 => pair_surj (e i.val).val
  have hmem : ∀ᶠ j in U, ∀ i, p i j ∈ (down C j).domain := by
    apply eventually_all.mpr
    intro i
    rw [← transfer_domain,hp]
    exact (e i.val).property
  have hinj : ∀ᶠ j in U, Function.Injective (fun i => p i j) := by
    unfold Function.Injective
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    rw [Ultrafilter.eventually_imp,eventually_const,← pair_eq, hp, hp]
    exact fun h => Fin.ext (e.injective (Subtype.ext h))
  filter_upwards [hmem,hinj,(transfer_smooth C).mp hg.1] with j hm hi hd
  have hden : (down C j).den ≠ 0 := by
    intro h
    have hz := (hm 0).2
    simp [h] at hz
  apply Chart.domain_infinite _ _ hden
  cases hc : (down C j).cubic with
  | false =>
    apply (Set.infinite_range_of_injective (f := fun x : ℚ => (x,(0 : ℚ)))
      (fun _ _ h => congrArg Prod.fst h)).mono
    rintro _ ⟨x,rfl⟩
    simp [Chart.source,hc]
  | true =>
    simp only [Chart.source,hc,if_true]
    apply maz _ _ (hd hc) (fun i => p i j) hi
    intro i
    simpa [Chart.source,hc] using (hm i).1

theorem transfer_good (maz : Mazur17) (hg : (up C).good) :
    ∀ᶠ j in U, (down C j).good :=
  ((transfer_smooth C).mp hg.1).and
    (((transfer_varying C).mp hg.2.1).and (transfer_infinite C maz hg))

/-- Degrees cannot increase under coefficient specialization. -/
lemma fixed_degree : ∃ D, ∀ j, (down C j).degreeLE D := by
  let f := fun i => (C.left i).natDegree + (C.right i).natDegree + 1
  refine ⟨C.den.natDegree + Finset.univ.sup f, fun j =>
    ⟨natDegree_map_le.trans (Nat.le_add_right _ _), fun i => ?_⟩⟩
  have h := Finset.le_sup (f := f) (Finset.mem_univ i)
  change (C.left i).natDegree + (C.right i).natDegree + 1 ≤ _ at h
  exact ⟨natDegree_map_le.trans (by omega), (Nat.succ_le_succ natDegree_map_le).trans (by omega)⟩

end Ultra
end RDS
