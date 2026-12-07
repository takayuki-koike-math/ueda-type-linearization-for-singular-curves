module
public import UedaTypeLinearization.Background.AnalyticGermNoetherian
public import UedaTypeLinearization.Background.ReducedCurveGeometry
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian

/-! Algebraic closure of the usual Weierstrass-division proof of
Noetherianity. The polynomial presentation of each actual quotient is an
EXPLICIT remaining premise, not a proved analytic division theorem and not
a replacement accepted background input. -/
@[expose] public section
open Set Polynomial
open scoped Manifold ContDiff
namespace Ueda.Extension
noncomputable section

theorem noetherian_of_nonzero_principal_quotients {R : Type*} [CommRing R]
    (h : ∀ f : R, f ≠ 0 → IsNoetherianRing (R ⧸ Ideal.span {f})) :
    IsNoetherianRing R := by
  apply (isNoetherianRing_iff_ideal_fg R).mpr
  intro I
  by_cases hI : I = ⊥
  · subst I; exact Submodule.fg_bot
  obtain ⟨f, hfI, hf⟩ := I.ne_bot_iff.mp hI
  let J : Ideal R := Ideal.span {f}
  letI := h f hf
  have hJI : J ≤ I := Ideal.span_le.mpr (by simpa using hfI)
  have hk : RingHom.ker (Ideal.Quotient.mk J) = J := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  apply Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective
    (f := Ideal.Quotient.mk J) (Ideal.fg_of_isNoetherianRing _) ?_
    Ideal.Quotient.mk_surjective
  rw [hk, inf_eq_right.mpr hJI]
  exact Submodule.fg_span_singleton f

theorem noetherian_of_coefficient_quotient_presentations {R : Type*} [CommRing R]
    (h : ∀ f : R, f ≠ 0 →
      ∃ φ : AnalyticCoefficientGerm[X] →+* (R ⧸ Ideal.span {f}),
        Function.Surjective φ) : IsNoetherianRing R := by
  apply noetherian_of_nonzero_principal_quotients
  intro f hf
  obtain ⟨φ, hφ⟩ := h f hf
  exact isNoetherianRing_of_surjective AnalyticCoefficientGerm[X] _ φ hφ

/-- A monic polynomial quotient is a finite module over the proved
Noetherian coefficient germ ring, with no analytic input. -/
theorem monic_coefficient_quotient_finite (p : AnalyticCoefficientGerm[X]) (hp : p.Monic) :
    Module.Finite AnalyticCoefficientGerm (AdjoinRoot p) := hp.finite_adjoinRoot

theorem monic_coefficient_quotient_noetherian (p : AnalyticCoefficientGerm[X])
    (hp : p.Monic) : IsNoetherianRing (AdjoinRoot p) := by
  letI := monic_coefficient_quotient_finite p hp
  exact IsNoetherianRing.of_finite AnalyticCoefficientGerm (AdjoinRoot p)

end
end Ueda.Extension

namespace Ueda.Background
variable (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

/-- This identifies the precise actual-germ quotient presentations still
needed for C05. The premise has NOT been discharged from C02. -/
theorem surfacePointNoetherian_of_coefficient_presentations
    (h : ∀ p : X,
      ∀ f : ↥(HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({p} : Set X)), f ≠ 0 →
        ∃ φ : Extension.AnalyticCoefficientGerm[X] →+*
          (↥(HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({p} : Set X)) ⧸ Ideal.span {f}),
          Function.Surjective φ) : SurfacePointNoetherian X := by
  intro p
  exact Extension.noetherian_of_coefficient_quotient_presentations (h p)

end Ueda.Background
