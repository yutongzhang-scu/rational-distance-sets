import Mathlib.RingTheory.DiscreteValuationRing.TFAE

namespace RDS
open IsLocalRing

def SmoothStalk (R : Type) [CommRing R] : Prop :=
  ∀ (_hl : IsLocalRing R),
    Module.finrank (ResidueField R) (CotangentSpace R) ≤ 1

theorem SmoothStalk.comparable {R : Type} [CommRing R] [IsLocalRing R] [IsDomain R] [IsNoetherianRing R] (h : SmoothStalk R) :
    PreValuationRing R := by
  have hc := @h ‹IsLocalRing R›
  haveI : ValuationRing R :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 5 1).mp hc
  infer_instance

end RDS
