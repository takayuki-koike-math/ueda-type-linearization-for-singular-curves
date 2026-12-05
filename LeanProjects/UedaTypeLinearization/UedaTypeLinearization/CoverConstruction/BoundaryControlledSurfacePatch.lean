module

public import UedaTypeLinearization.CoverConstruction.BoundaryTraceGeometry
public import UedaTypeLinearization.CoverConstruction.CenteredChartExtension

/-!
# Choose the fibre margin before constructing a surface extension patch

Round14: new, UNCOMPILED proof scripts. We keep the verified LocalSurfacePatch
interface. A smaller fibre radius is chosen inside an ordinary preparation;
only then is the old extension/collar theorem applied. A separate outer model
controls the closed box, so boundary traces and compact closure are proved.
Neither of these conclusions is added to the classical input propositions.
-/

@[expose] public section
open Set Metric Filter Polynomial
open scoped Topology ContDiff Manifold BoundedContinuousFunction
namespace Ueda.Extension
noncomputable section

/-- Restrict ONLY the fibre radius of ordinary preparation. No operator has
been chosen yet; this is not restriction of an already selected extension. -/
def PlanePreparation.withFiber {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)}
    (Q : PlanePreparation s Ω) (b : ℝ) (hb : 0 < b) (hbQ : b ≤ Q.fiberRadius) :
    PlanePreparation s Ω where
  coordinateChange := Q.coordinateChange
  degree := Q.degree
  degree_pos := Q.degree_pos
  baseRadius := Q.baseRadius
  fiberRadius := b
  baseRadius_pos := Q.baseRadius_pos
  fiberRadius_pos := hb
  coefficient := Q.coefficient
  unit := Q.unit
  mapsTo := fun z hz => Q.mapsTo ⟨hz.1, ball_subset_ball hbQ hz.2⟩
  coefficient_analytic := Q.coefficient_analytic
  leading_one := Q.leading_one
  lower_zero := Q.lower_zero
  unit_analytic := Q.unit_analytic.mono (fun z hz => ⟨hz.1, ball_subset_ball hbQ hz.2⟩)
  unit_nonzero := fun z hz => Q.unit_nonzero z ⟨hz.1, ball_subset_ball hbQ hz.2⟩
  factorization := fun z hz => Q.factorization z ⟨hz.1, ball_subset_ball hbQ hz.2⟩

/-- An actual lifted coordinate domain is precisely the image under inverse
chart followed after the linear preparation coordinates. -/
theorem surfaceChartLift_linear_image_eq
    {X : Type*} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
    (p : X) (L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ)) (A : Set (ℂ × ℂ))
    (hA : MapsTo L A (centeredSurfaceChart p).target) :
    surfaceChartLift p (L '' A) =
      (fun z => (centeredSurfaceChart p).symm (L z)) '' A := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨z, hz, hzx⟩ := hx.2
    refine ⟨z, hz, ?_⟩
    change (centeredSurfaceChart p).symm (L z) = x
    rw [hzx]
    exact (centeredSurfaceChart p).left_inv hx.1
  · rintro x ⟨z, hz, rfl⟩
    refine ⟨(centeredSurfaceChart p).map_target (hA hz), ?_⟩
    change centeredSurfaceChart p ((centeredSurfaceChart p).symm (L z)) ∈ L '' A
    rw [(centeredSurfaceChart p).right_inv (hA hz)]
    exact mem_image_of_mem L hz

/-- Ordinary local inputs now give a patch whose ENTIRE closure is compact
and subordinate, and whose zero set satisfies the boundary trace. The same
patch carries the old actual extension operator and the old collar family.
No boundary-trace, compact-closure, or operator-existence input is assumed. -/
theorem exists_boundaryControlledLocalSurfacePatch
    {X : Type*} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
    (hStein : Ueda.Background.PolydiscSteinExtension)
    (hPrep : Ueda.Background.PlaneWeierstrassPreparation)
    (hSimple : Ueda.Background.ReducedWeierstrassSimpleFibres)
    (p : X) (O : Set X) (hO : IsOpen O) (hpO : p ∈ O) (s : X → ℂ)
    (hs : AnalyticOnNhd ℂ (surfaceEquationInChart p s) (surfaceChartDomain p O))
    (hs0 : s p = 0) (hred : NoRepeatedAnalyticFactorAt (surfaceEquationInChart p s) 0) :
    ∃ P : LocalSurfacePatch p s,
      closure P.domain ⊆ O ∧ IsCompact (closure P.domain) ∧
      {x | s x = 0} ∩ closure P.domain ⊆ closure P.center := by
  let Ω := surfaceChartDomain p O
  have hΩ : IsOpen Ω := isOpen_surfaceChartDomain p hO
  have h0 : (0 : ℂ × ℂ) ∈ Ω := zero_mem_surfaceChartDomain p hpO
  have hs00 : surfaceEquationInChart p s 0 = 0 := by
    simpa only [surfaceEquationInChart, centeredSurfaceChart_inverse_zero] using hs0
  obtain ⟨Q₀⟩ := exists_planePreparation_of_reduced hPrep Ω hΩ h0
    (surfaceEquationInChart p s) hs hs00 hred
  let b : ℝ := Q₀.fiberRadius / 2
  have hb : 0 < b := half_pos Q₀.fiberRadius_pos
  have hbb : b < Q₀.fiberRadius := half_lt_self Q₀.fiberRadius_pos
  let Q := Q₀.withFiber b hb hbb.le
  let S : ℂ × ℂ → ℂ := fun z => surfaceEquationInChart p s (Q₀.coordinateChange z)
  have hS : AnalyticOnNhd ℂ S (planePolydisc Q₀.baseRadius Q₀.fiberRadius) :=
    Q₀.equation_analytic hs
  -- Root control and vertical regularity are proved on the OUTER domain.
  obtain ⟨r, hr, hrR, hdegree, hsep, hroots, hvertical⟩ :=
    exists_prepared_radius_with_vertical_regularity Q₀.coefficient Q₀.degree Q₀.degree_pos
      Q₀.baseRadius Q₀.fiberRadius (b / 2) Q₀.baseRadius_pos (half_pos hb)
      Q₀.coefficient_analytic Q₀.leading_one Q₀.lower_zero
      (Q₀.resultant_not_zero_germ hSimple hred) S Q₀.unit Q₀.unit_analytic
      Q₀.unit_nonzero Q₀.factorization
  -- The bounded extension is constructed only AFTER choosing the inner fibre.
  obtain ⟨rE, hrE, hrER, hlocal⟩ :=
    Q.exists_extension_and_collar_in_original_coordinates hStein hSimple hs hred
  let outer : ℝ := min r rE / 2
  have houter : 0 < outer := half_pos (lt_min hr hrE)
  have houtR : outer < r := (half_lt_self (lt_min hr hrE)).trans_le (min_le_left r rE)
  have houtE : outer < rE := (half_lt_self (lt_min hr hrE)).trans_le (min_le_right r rE)
  have houtBase : outer < Q.baseRadius := houtE.trans hrER
  let a : ℝ := outer / 2
  let a₁ : ℝ := a / 2
  let a₀ : ℝ := a₁ / 2
  have ha : 0 < a := half_pos houter
  have hao : a < outer := half_lt_self houter
  have ha₁ : 0 < a₁ := half_pos ha
  have ha₁a : a₁ < a := half_lt_self ha
  have ha₀ : 0 < a₀ := half_pos ha₁
  have ha₀₁ : a₀ < a₁ := half_lt_self ha₁
  have har : a < r := hao.trans houtR
  have haR : a < Q₀.baseRadius := har.trans hrR
  obtain ⟨D, hD, E, hE, hres, hcollar⟩ := hlocal a ha (hao.trans houtE)
  have hVΩ : Q.originalDomain a ⊆ Ω := Q.originalDomain_subset (hao.trans houtBase).le
  obtain ⟨E', hE', hres'⟩ := exists_surface_extension_of_coordinate_extension p s
    (Q.originalDomain a) (hVΩ.trans inter_subset_left) D hD.le E hE hres
  obtain ⟨ε, hε, hbranches⟩ := hcollar a₀ ha₀ (ha₀₁.trans ha₁a)
  let P : LocalSurfacePatch p s := {
    center_zero := hs0
    coordinateDomain := Ω
    coordinate_open := hΩ
    coordinate_zero := h0
    coordinate_subset := inter_subset_left
    preparation := Q
    outerRadius := outer
    outer_pos := houter
    outer_lt := houtBase
    radius := a
    radius_pos := ha
    radius_lt := hao
    innerRadius := a₁
    inner_pos := ha₁
    inner_lt := ha₁a
    collarInnerRadius := a₀
    collarInner_pos := ha₀
    collarInner_lt := ha₀₁
    factor := D
    factor_pos := hD
    extension := E'
    norm_extension := hE'
    restriction := hres'
    width := ε
    width_pos := hε
    branches := by
      intro q hq
      apply hbranches q
      exact ⟨hq.1, ⟨⟨closedBall_subset_closedBall houtE.le hq.2.1.1,
        hq.2.1.2⟩, hq.2.2⟩⟩
  }
  let A : Set (ℂ × ℂ) := planePolydisc a b
  let K : Set (ℂ × ℂ) := closedPlanePolydisc a b
  let f : (ℂ × ℂ) → X := fun z => (centeredSurfaceChart p).symm (Q₀.coordinateChange z)
  have hAK : A ⊆ K := planePolydisc_subset_closed a b
  have hK : IsCompact K := isCompact_closedPlanePolydisc a b
  have hKouter : K ⊆ planePolydisc Q₀.baseRadius Q₀.fiberRadius := by
    intro z hz
    exact ⟨closedBall_subset_ball haR hz.1, closedBall_subset_ball hbb hz.2⟩
  have hLK : MapsTo Q₀.coordinateChange K (centeredSurfaceChart p).target := by
    intro z hz
    exact (Q₀.mapsTo (hKouter hz)).1
  have hf : ContinuousOn f K :=
    (centeredSurfaceChart p).continuousOn_symm.comp Q₀.coordinateChange.continuous.continuousOn hLK
  have hfO : MapsTo f K O := by
    intro z hz
    exact (Q₀.mapsTo (hKouter hz)).2
  have hdomain : P.domain = f '' A := by
    change surfaceChartLift p (Q₀.coordinateChange '' A) = f '' A
    exact surfaceChartLift_linear_image_eq p Q₀.coordinateChange A (fun z hz => hLK (hAK hz))
  have hcl : closure P.domain ⊆ f '' K := by
    rw [hdomain]
    exact closure_image_subset_compact_container f hAK hK hf
  have hplane : ∀ z ∈ K, s (f z) = 0 →
      z ∈ closure {w | w ∈ A ∧ s (f w) = 0} := by
    change ∀ z ∈ closedPlanePolydisc a b, S z = 0 →
      z ∈ closure {w | w ∈ planePolydisc a b ∧ S w = 0}
    apply zero_mem_closure_planePolydisc_of_vertical S Q₀.baseRadius a b ha haR
      (hS.mono (fun z hz => ⟨hz.1, ball_subset_ball hbb.le hz.2⟩))
    · intro z hz hz0
      have hzouter := hKouter hz
      have hroot : (coefficientPolynomial Q₀.coefficient (Q₀.degree + 1) z.1).eval z.2 = 0 := by
        have hmul := (Q₀.factorization z hzouter).symm.trans hz0
        exact (mul_eq_zero.mp hmul).resolve_left (Q₀.unit_nonzero z hzouter)
      exact (hroots z.1 (closedBall_subset_closedBall har.le hz.1) z.2 hroot).trans
        (half_lt_self hb)
    · intro z hz hzbase hz0
      exact hvertical z.1 (closedBall_subset_closedBall har.le hz.1) hzbase z.2
        (hKouter hz).2 hz0
  refine ⟨P, ?_, (hK.image_of_continuousOn hf).of_isClosed_subset isClosed_closure hcl, ?_⟩
  · exact hcl.trans (image_subset_iff.mpr hfO)
  · change {x | s x = 0} ∩ closure P.domain ⊆ closure {x | x ∈ P.domain ∧ s x = 0}
    rw [hdomain]
    exact boundary_trace_image_of_compact_container f s hAK hK hf hplane

end
end Ueda.Extension
