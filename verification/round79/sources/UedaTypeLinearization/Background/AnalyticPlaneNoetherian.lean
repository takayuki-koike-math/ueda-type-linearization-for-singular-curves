module
public import UedaTypeLinearization.Background.AnalyticPlaneGerms
public import UedaTypeLinearization.Background.PreparedGermDivision

/-! Weierstrass preparation and the proved analytic division produce
surjective polynomial presentations of all nonunit principal quotients.
Noetherianity is then derived, with exactly C02 and C04 as background. -/
@[expose] public section
open Set Filter Metric Polynomial
open scoped Topology
namespace Ueda.Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace AnalyticPlaneGerm

theorem quotient_surjective_of_division {R A : Type*} [CommRing R] [CommRing A]
    (φ : A →+* R) (f : R)
    (h : ∀ g : R, ∃ r : A, ∃ q : R, g = φ r + f * q) :
    Function.Surjective ((Ideal.Quotient.mk (Ideal.span {f})).comp φ) := by
  intro y
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨r, q, he⟩ := h g
  refine ⟨r, ?_⟩
  change Ideal.Quotient.mk (Ideal.span {f}) (φ r) = Ideal.Quotient.mk (Ideal.span {f}) g
  rw [he, map_add, map_mul]
  have hz : Ideal.Quotient.mk (Ideal.span {f}) f = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (mem_singleton f))
  rw [hz, zero_mul, add_zero]

theorem polynomial_division_after_preparation
    (hPrep : Background.PlaneWeierstrassPreparation)
    (hAnalytic : Background.PlaneHolomorphicAnalytic)
    (f : AnalyticPlaneGerm) (hf : f ≠ 0) (hv : value f = 0) :
    ∃ φ : AnalyticCoefficientGerm[X] →+* AnalyticPlaneGerm,
      ∀ g : AnalyticPlaneGerm, ∃ r : AnalyticCoefficientGerm[X],
        ∃ q : AnalyticPlaneGerm, g = φ r + f * q := by
  obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff_ball.mp f.representative_analytic.eventually_analyticAt
  have hs0 : f.representative 0 = 0 := by
    exact (congrArg Germ.value f.representative_germ).trans hv
  have hn : ¬ ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), f.representative z = 0 := by
    intro hz
    apply hf
    apply Subtype.ext
    rw [← f.representative_germ]
    exact Germ.coe_eq.mpr hz
  obtain ⟨Q⟩ := hPrep (ball 0 δ) isOpen_ball (mem_ball_self hδ) f.representative hs hs0 hn
  let L := Q.coordinateChange
  have h0 : (0 : ℂ × ℂ) ∈ planePolydisc Q.baseRadius Q.fiberRadius :=
    ⟨mem_ball_self Q.baseRadius_pos, mem_ball_self Q.fiberRadius_pos⟩
  let v : AnalyticPlaneGerm := ofFun (fun z => (Q.unit z)⁻¹)
    ((Q.unit_analytic 0 h0).inv (Q.unit_nonzero 0 h0))
  have hvP : ((fun z : ℂ × ℂ =>
      (coefficientPolynomial Q.coefficient (Q.degree + 1) z.1).eval z.2) :
      Germ (𝓝 (0 : ℂ × ℂ)) ℂ) = v.val * (pullLinear L f).val := by
    change _ = ((fun z => (Q.unit z)⁻¹) : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) *
      f.val.compTendsto L (linear_tendsto_zero L)
    rw [← f.representative_germ]
    apply Germ.coe_eq.mpr
    filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds h0] with z hz
    change _ = (Q.unit z)⁻¹ * f.representative (L z)
    rw [Q.factorization z hz]
    rw [← mul_assoc, inv_mul_cancel₀ (Q.unit_nonzero z hz), one_mul]
  refine ⟨(pullLinear L.symm).comp polynomial, ?_⟩
  intro g
  obtain ⟨r, _, q, hq, he⟩ := prepared_polynomial_divides_every_germ hAnalytic
    Q.coefficient Q.degree Q.baseRadius Q.baseRadius_pos Q.coefficient_analytic Q.leading_one
    Q.lower_zero (pullLinear L g).representative (pullLinear L g).representative_analytic
  let qg : AnalyticPlaneGerm := ofFun q hq
  have he' : pullLinear L g = polynomial r + (pullLinear L f) * (v * qg) := by
    apply Subtype.ext
    rw [← (pullLinear L g).representative_germ]
    rw [he, hvP]
    change _ = AnalyticCoefficientGerm.planePolynomial r + (pullLinear L f).val * (v.val * qg.val)
    change _ = AnalyticCoefficientGerm.planePolynomial r + (pullLinear L f).val * (v.val *
      (q : Germ (𝓝 (0 : ℂ × ℂ)) ℂ))
    ring
  refine ⟨r, pullLinear L.symm (v * qg), ?_⟩
  have hh := congrArg (pullLinear L.symm) he'
  simpa only [map_add, map_mul, pullLinear_symm_apply, RingHom.comp_apply] using hh

theorem analyticPlane_noetherian
    (hPrep : Background.PlaneWeierstrassPreparation)
    (hAnalytic : Background.PlaneHolomorphicAnalytic) : IsNoetherianRing AnalyticPlaneGerm := by
  apply noetherian_of_nonzero_principal_quotients
  intro f hf
  by_cases hv : value f = 0
  · obtain ⟨φ, hφ⟩ := polynomial_division_after_preparation hPrep hAnalytic f hf hv
    exact isNoetherianRing_of_surjective AnalyticCoefficientGerm[X] _ _
      (quotient_surjective_of_division φ f hφ)
  · rw [Ideal.span_singleton_eq_top.mpr (isUnit_of_value_ne_zero f hv)]
    infer_instance

end AnalyticPlaneGerm
end
end Ueda.Extension
