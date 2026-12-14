import RationalDistance.Stalk
import Mathlib.RingTheory.Localization.AtPrime.Basic
namespace RDS
open MvPolynomial
variable {K : Type} [Field K] {d : ℕ} {S : Set (Vec K d)} {x : Vec K d}

theorem point_stalk (hp : PrimeEquations S) (hx : x ∈ S) :
    IsLocalRing (Localization (denominators S x)) ∧
    IsDomain (Localization (denominators S x)) := by
  letI := hp.isPrime
  let e : CoordRing S →+* K := Ideal.Quotient.lift (equations S) (eval x)
    (fun _ h => h x hx)
  let P := RingHom.ker e
  haveI : P.IsPrime := RingHom.ker_isPrime e
  have he : denominators S x = P.primeCompl := by
    ext z
    constructor
    · rintro ⟨p,hn,rfl⟩
      exact hn
    · obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
      exact fun h => ⟨p,h,rfl⟩
  rw [he]
  exact ⟨inferInstance,inferInstance⟩
end RDS
