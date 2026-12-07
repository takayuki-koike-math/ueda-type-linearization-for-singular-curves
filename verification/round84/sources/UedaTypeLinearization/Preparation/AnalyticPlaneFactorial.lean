module
public import UedaTypeLinearization.Preparation.PreparedAssociation
public import UedaTypeLinearization.Preparation.DistinguishedPrime
public import UedaTypeLinearization.Preparation.PlanePreparationDerived
public import UedaTypeLinearization.Background.AnalyticPlaneNoetherian
public import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain

/-! Factoriality of the actual convergent analytic plane-germ ring.
The only remaining analytic premise is C04. General regular-local-ring
factoriality is not assumed in this construction. -/
@[expose] public section
open Polynomial
namespace Ueda.Extension.AnalyticPlaneGerm
noncomputable section

theorem analyticPlane_irreducible_prime (hA : Background.PlaneHolomorphicAnalytic)
    (f : AnalyticPlaneGerm) (hf : Irreducible f) : Prime f := by
  have hv : value f = 0 := by
    by_contra hv
    exact hf.not_isUnit (isUnit_of_value_ne_zero f hv)
  obtain ⟨L, p, hp, hc, he⟩ := exists_prepared_associate hA f hf.ne_zero hv
  have hl : Irreducible (linearEquiv L f) := (MulEquiv.irreducible_iff _).mpr hf
  have hip : Irreducible (polynomial p) := he.irreducible_iff.mp hl
  have hpp : Prime (polynomial p) := distinguished_image_prime hA p hp hc hip
  exact (MulEquiv.prime_iff (linearEquiv L)).mp (he.prime_iff.mpr hpp)

theorem analyticPlane_uniqueFactorization (hA : Background.PlaneHolomorphicAnalytic) :
    UniqueFactorizationMonoid AnalyticPlaneGerm := by
  letI : IsNoetherianRing AnalyticPlaneGerm :=
    analyticPlane_noetherian (Background.planeWeierstrassPreparation_proved hA) hA
  exact { irreducible_iff_prime := ⟨analyticPlane_irreducible_prime hA _, fun h => h.irreducible⟩ }

end
end Ueda.Extension.AnalyticPlaneGerm
