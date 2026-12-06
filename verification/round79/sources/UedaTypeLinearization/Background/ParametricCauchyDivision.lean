module
public import UedaTypeLinearization.LocalExtension.ParametricCircle
public import UedaTypeLinearization.LocalExtension.CauchyRemainder
public import UedaTypeLinearization.LocalExtension.CoefficientHolomorphy
public import UedaTypeLinearization.Background.ReducedCurveGeometry
public import UedaTypeLinearization.Background.CoefficientResultantGerms

/-! Joint complex smoothness of the actual Cauchy quotient. Parameter
differentiation is proved in arbitrary Banach targets and iterated, so the
surface analyticity input C04 can be used without a Hartogs assumption. -/
@[expose] public section
open Set Metric Filter MeasureTheory Polynomial
open scoped Topology Interval ContDiff
open scoped BigOperators
namespace Ueda.Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
section General
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem hasFDerivAt_circleIntegral_of_joint_contDiffOn_general
    {U : Set E} (hU : IsOpen U) (f : E → ℂ → F)
    (z₀ : ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hf : ContDiffOn ℂ 1 f.uncurry (U ×ˢ sphere z₀ ρ)) (x : E) (hx : x ∈ U) :
    HasFDerivAt (fun x => ∮ t in C(z₀, ρ), f x t)
      (∮ t in C(z₀, ρ), fderiv ℂ (fun x => f x t) x) x := by
  let γ : ℝ → ℂ := circleMap z₀ ρ
  let w : ℝ → ℂ := deriv γ
  let G : E → ℝ → F := fun x θ => w θ • f x (γ θ)
  have hγ : Continuous γ := continuous_circleMap z₀ ρ
  have hγmem (θ : ℝ) : γ θ ∈ sphere z₀ ρ :=
    circleMap_mem_sphere z₀ hρ θ
  have hw : Continuous w := by
    change Continuous (fun θ : ℝ => deriv (circleMap z₀ ρ) θ)
    simp only [deriv_circleMap]
    fun_prop
  have hpath : Continuous (fun p : E × ℝ => (p.1, γ p.2)) :=
    continuous_fst.prodMk (hγ.comp continuous_snd)
  have hmaps : MapsTo (fun p : E × ℝ => (p.1, γ p.2))
      (U ×ˢ [[0, 2 * Real.pi]]) (U ×ˢ sphere z₀ ρ) := by
    intro p hp
    exact ⟨hp.1, hγmem p.2⟩
  have hslice (t : ℂ) (ht : t ∈ sphere z₀ ρ) :
      DifferentiableOn ℂ (fun x => f x t) U := by
    have hi : DifferentiableOn ℂ (fun x : E => (x, t)) U := by fun_prop
    exact hf.differentiableOn_one.comp hi
      (fun x hx => (⟨hx, ht⟩ : (x, t) ∈ U ×ˢ sphere z₀ ρ))
  have hpartial : ContinuousOn
      (fun p : E × ℂ => fderiv ℂ (fun x => f x p.2) p.1)
      (U ×ˢ sphere z₀ ρ) :=
    (hf.fderiv_left hU (n := 0)).continuousOn
  have hGcont : ContinuousOn G.uncurry (U ×ˢ [[0, 2 * Real.pi]]) := by
    exact (hw.comp continuous_snd).continuousOn.smul
      (hf.continuousOn.comp hpath.continuousOn hmaps)
  have hGdiff : ∀ θ ∈ [[0, 2 * Real.pi]],
      DifferentiableOn ℂ (fun x => G x θ) U := by
    intro θ _
    exact (hslice (γ θ) (hγmem θ)).const_smul (w θ)
  have hGpartial : ContinuousOn
      (fun p : E × ℝ => fderiv ℂ (fun x => G x p.2) p.1)
      (U ×ˢ [[0, 2 * Real.pi]]) := by
    have hcont : ContinuousOn
        (fun p : E × ℝ => w p.2 • fderiv ℂ (fun x => f x (γ p.2)) p.1)
        (U ×ˢ [[0, 2 * Real.pi]]) :=
      (hw.comp continuous_snd).continuousOn.smul
        (hpartial.comp hpath.continuousOn hmaps)
    apply hcont.congr
    intro p hp
    exact (((hslice (γ p.2) (hγmem p.2) p.1 hp.1).differentiableAt
      (hU.mem_nhds hp.1)).hasFDerivAt.const_smul (w p.2)).fderiv
  have hder := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (𝕜 := ℂ) (μ := volume) (f := G) (a := 0) (b := 2 * Real.pi) (hU.mem_nhds hx)
    hGcont hGdiff hGpartial
  have he : (fun θ : ℝ => fderiv ℂ (fun x => G x θ) x) =
      (fun θ : ℝ => w θ • fderiv ℂ (fun x => f x (γ θ)) x) := by
    funext θ
    exact (((hslice (γ θ) (hγmem θ) x hx).differentiableAt
      (hU.mem_nhds hx)).hasFDerivAt.const_smul (w θ)).fderiv
  change HasFDerivAt (fun y => ∫ θ : ℝ in 0..2 * Real.pi, G y θ)
    (∫ θ : ℝ in 0..2 * Real.pi, w θ • fderiv ℂ (fun x => f x (γ θ)) x) x
  simpa only [he] using hder

theorem contDiffOn_circleIntegral_general_nat (m : ℕ)
    {U : Set E} (hU : IsOpen U) (f : E → ℂ → F)
    (z₀ : ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hf : ContDiffOn ℂ ∞ f.uncurry (U ×ˢ sphere z₀ ρ)) :
    ContDiffOn ℂ m (fun x => ∮ t in C(z₀, ρ), f x t) U := by
  have hd := hasFDerivAt_circleIntegral_of_joint_contDiffOn_general hU f z₀ ρ hρ
    (hf.of_le (by simp))
  induction m generalizing F with
  | zero => exact contDiffOn_zero.mpr (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hpartial : ContDiffOn ℂ ∞
        (fun p : E × ℂ => fderiv ℂ (fun x => f x p.2) p.1) (U ×ˢ sphere z₀ ρ) :=
      hf.fderiv_left hU
    have hi := ih (fun x t => fderiv ℂ (fun x => f x t) x) hpartial
      (hasFDerivAt_circleIntegral_of_joint_contDiffOn_general hU _ z₀ ρ hρ
        (hpartial.of_le (by simp)))
    apply hi.congr
    intro x hx
    exact (hd x hx).fderiv

theorem contDiffOn_circleIntegral_general
    {U : Set E} (hU : IsOpen U) (f : E → ℂ → F)
    (z₀ : ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hf : ContDiffOn ℂ ∞ f.uncurry (U ×ˢ sphere z₀ ρ)) :
    ContDiffOn ℂ ∞ (fun x => ∮ t in C(z₀, ρ), f x t) U :=
  contDiffOn_infty.mpr (fun m => contDiffOn_circleIntegral_general_nat m hU f z₀ ρ hρ hf)
end General

/-- The very same contour quotient is jointly complex smooth in (x,y).
No root enumeration, separability or reducedness hypothesis is used. -/
theorem contDiffOn_coefficientCauchyQuotient_joint
    {U : Set ℂ} (hU : IsOpen U) (c : ℂ → ℕ → ℂ) (κ : ℕ)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) U)
    (ρ : ℝ) (hρ : 0 < ρ) (F : ℂ × ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (U ×ˢ sphere 0 ρ))
    (hP : ∀ x ∈ U, ∀ t ∈ sphere 0 ρ,
      (coefficientPolynomial c (κ + 1) x).eval t ≠ 0) :
    ContDiffOn ℂ ∞
      (fun z : ℂ × ℂ => coefficientCauchyQuotient c κ z.1 ρ (fun t => F (z.1, t)) z.2)
      (U ×ˢ ball 0 ρ) := by
  let W : Set (ℂ × ℂ) := U ×ˢ ball 0 ρ
  let g : (ℂ × ℂ) → ℂ → ℂ := fun z t =>
    (t - z.2)⁻¹ * (F (z.1, t) / (coefficientPolynomial c (κ + 1) z.1).eval t)
  have hfirst : AnalyticOnNhd ℂ (fun w : (ℂ × ℂ) × ℂ => w.1.1) (W ×ˢ sphere 0 ρ) :=
    analyticOnNhd_fst.comp analyticOnNhd_fst (fun _ _ => mem_univ _)
  have hsecond : AnalyticOnNhd ℂ (fun w : (ℂ × ℂ) × ℂ => w.1.2) (W ×ˢ sphere 0 ρ) :=
    analyticOnNhd_snd.comp analyticOnNhd_fst (fun _ _ => mem_univ _)
  have htime : AnalyticOnNhd ℂ (fun w : (ℂ × ℂ) × ℂ => w.2) (W ×ˢ sphere 0 ρ) :=
    analyticOnNhd_snd
  have hnum : AnalyticOnNhd ℂ (fun w : (ℂ × ℂ) × ℂ => F (w.1.1, w.2))
      (W ×ˢ sphere 0 ρ) :=
    hF.comp (hfirst.prod htime) (fun _ hw => ⟨hw.1.1, hw.2⟩)
  have hcoeff : ∀ i < κ + 1, AnalyticOnNhd ℂ
      (fun w : (ℂ × ℂ) × ℂ => c w.1.1 i) (W ×ˢ sphere 0 ρ) :=
    fun i hi => (hc i hi).comp hfirst (fun _ hw => hw.1.1)
  have hden : AnalyticOnNhd ℂ
      (fun w : (ℂ × ℂ) × ℂ => (coefficientPolynomial c (κ + 1) w.1.1).eval w.2)
      (W ×ˢ sphere 0 ρ) := by
    simpa only [coefficientPolynomial_comp_parameter] using
      analyticOnNhd_coefficientPolynomial_eval_substitution
        (fun w : (ℂ × ℂ) × ℂ => c w.1.1) htime (κ + 1) hcoeff
  have hg : AnalyticOnNhd ℂ g.uncurry (W ×ˢ sphere 0 ρ) :=
    ((htime.sub hsecond).inv (fun w hw => circle_sub_ne_zero_of_mem_ball hw.1.2 hw.2)).mul
      (hnum.div hden (fun w hw => hP w.1.1 hw.1.1 w.2 hw.2))
  have hI := contDiffOn_circleIntegral_general (hU.prod isOpen_ball) g 0 ρ hρ.le
    hg.contDiffOn_of_completeSpace
  have hconst : ContDiffOn ℂ ∞
      (fun _ : ℂ × ℂ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹) W := contDiffOn_const
  exact (hconst.smul hI).congr (fun z _ => by rfl)

/-- C04 converts the proved joint complex smoothness to analytic germs.
This helper is conditional ONLY on the already registered C04. -/
theorem analyticOnNhd_coefficientCauchyQuotient_joint
    (hAnalytic : Background.PlaneHolomorphicAnalytic)
    {U : Set ℂ} (hU : IsOpen U) (c : ℂ → ℕ → ℂ) (κ : ℕ)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) U)
    (ρ : ℝ) (hρ : 0 < ρ) (F : ℂ × ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (U ×ˢ sphere 0 ρ))
    (hP : ∀ x ∈ U, ∀ t ∈ sphere 0 ρ,
      (coefficientPolynomial c (κ + 1) x).eval t ≠ 0) :
    AnalyticOnNhd ℂ
      (fun z : ℂ × ℂ => coefficientCauchyQuotient c κ z.1 ρ (fun t => F (z.1, t)) z.2)
      (U ×ˢ ball 0 ρ) :=
  hAnalytic _ (hU.prod isOpen_ball) _
    (contDiffOn_coefficientCauchyQuotient_joint hU c κ hc ρ hρ F hF hP)

/-- Parameter-dependent analytic division, with the existing explicit
contour remainder and quotient, valid also at repeated roots. -/
theorem analytic_parametric_cauchy_division
    (hAnalytic : Background.PlaneHolomorphicAnalytic)
    {U : Set ℂ} (hU : IsOpen U) (c : ℂ → ℕ → ℂ) (κ : ℕ)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) U)
    (ρ : ℝ) (hρ : 0 < ρ) (F : ℂ × ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (U ×ˢ closedBall 0 ρ))
    (hP : ∀ x ∈ U, ∀ t ∈ sphere 0 ρ,
      (coefficientPolynomial c (κ + 1) x).eval t ≠ 0) :
    ∃ Q : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ Q (U ×ˢ ball 0 ρ) ∧
      ∀ z ∈ U ×ˢ ball 0 ρ,
        F z - (coefficientContourPolynomial c κ z.1 ρ (fun t => F (z.1, t))).eval z.2 =
          (coefficientPolynomial c (κ + 1) z.1).eval z.2 * Q z := by
  refine ⟨fun z => coefficientCauchyQuotient c κ z.1 ρ (fun t => F (z.1, t)) z.2,
    analyticOnNhd_coefficientCauchyQuotient_joint hAnalytic hU c κ hc ρ hρ F
      (hF.mono (fun _ hz => ⟨hz.1, sphere_subset_closedBall hz.2⟩)) hP, ?_⟩
  intro z hz
  have hslice : AnalyticOnNhd ℂ (fun t => F (z.1, t)) (closedBall 0 ρ) :=
    hF.comp (analyticOnNhd_const.prod analyticOnNhd_id) (fun t ht => ⟨hz.1, ht⟩)
  exact coefficientContourPolynomial_cauchy_division c κ z.1 ρ hρ
    (fun t => F (z.1, t)) hslice (hP z.1 hz.1) z.2 hz.2

theorem coefficientPolynomial_eq_sum (d : ℂ → ℕ → ℂ) (n : ℕ) (x : ℂ) :
    coefficientPolynomial d n x = ∑ j ∈ Finset.range n, C (d x j) * X ^ j := by
  induction n with
  | zero => simp [coefficientPolynomial]
  | succ n ih => simp only [coefficientPolynomial, Finset.sum_range_succ, ih]

/-- The analytic division identity is transported to actual two-variable
function germs and a polynomial over the actual analytic coefficient ring.
This is not yet a presentation of every surface point quotient. -/
theorem analytic_parametric_division_germ
    (hAnalytic : Background.PlaneHolomorphicAnalytic)
    {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (c : ℂ → ℕ → ℂ) (κ : ℕ)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) U)
    (ρ : ℝ) (hρ : 0 < ρ) (F : ℂ × ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (U ×ˢ closedBall 0 ρ))
    (hP : ∀ x ∈ U, ∀ t ∈ sphere 0 ρ,
      (coefficientPolynomial c (κ + 1) x).eval t ≠ 0) :
    ∃ r : AnalyticCoefficientGerm[X], r.degree < (κ : WithBot ℕ) ∧
      ∃ q : ℂ × ℂ → ℂ, AnalyticAt ℂ q 0 ∧
      (F : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) = AnalyticCoefficientGerm.planePolynomial r +
        ((fun z : ℂ × ℂ => (coefficientPolynomial c (κ + 1) z.1).eval z.2) :
          Germ (𝓝 (0 : ℂ × ℂ)) ℂ) * (q : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) := by
  let d : ℂ → ℕ → ℂ := fun x j =>
    coefficientContourCoefficient c κ x ρ (fun t => F (x, t)) j
  have hd (j : ℕ) : AnalyticAt ℂ (fun x => d x j) 0 :=
    analyticOnNhd_coefficientContourCoefficient hU c κ hc ρ hρ.le F
      (hF.mono (fun _ hz => ⟨hz.1, sphere_subset_closedBall hz.2⟩)) hP j 0 h0
  let a : ℕ → AnalyticCoefficientGerm := fun j => AnalyticCoefficientGerm.ofFun _ (hd j)
  obtain ⟨q, hq, he⟩ := analytic_parametric_cauchy_division hAnalytic hU c κ hc ρ hρ F hF hP
  refine ⟨finiteCoefficientPolynomial a κ, finiteCoefficientPolynomial_degree_lt a κ,
    q, hq 0 ⟨h0, mem_ball_self hρ⟩, ?_⟩
  rw [AnalyticCoefficientGerm.finite_polynomial_plane a d κ (fun _ _ => rfl)]
  apply Germ.coe_eq.mpr
  filter_upwards [(hU.prod isOpen_ball).mem_nhds
    (show (0 : ℂ × ℂ) ∈ U ×ˢ ball 0 ρ from ⟨h0, mem_ball_self hρ⟩)] with z hz
  have hR : coefficientPolynomial d κ z.1 =
      coefficientContourPolynomial c κ z.1 ρ (fun t => F (z.1, t)) := by
    simp only [coefficientPolynomial_eq_sum, coefficientContourPolynomial,
      Polynomial.smul_eq_C_mul, d]
  change F z = (coefficientPolynomial d κ z.1).eval z.2 +
    (coefficientPolynomial c (κ + 1) z.1).eval z.2 * q z
  rw [hR]
  exact (sub_eq_iff_eq_add.mp (he z hz)).trans (add_comm _ _)

end
end Ueda.Extension
