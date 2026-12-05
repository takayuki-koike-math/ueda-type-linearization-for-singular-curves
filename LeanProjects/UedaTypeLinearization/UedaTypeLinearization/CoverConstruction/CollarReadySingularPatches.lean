module

public import UedaTypeLinearization.CoverConstruction.AdaptedRegularSelection

/-!
# Retain the collar-access certificate in the actual singular-patch construction

Round15: NEW, UNCOMPILED. The Round14 proof setup is reused as a strengthened
constructor so that its proved root-margin data are NOT discarded at the
existential boundary. This is not a claim about every old abstract patch.
The unchanged Round14 theorem remains available and byte-for-byte intact.
A local root estimate plus the inverse-chart identities prove that every zero
in the closed patch outside its inner domain lies in its displayed collar.
The family theorem constructs this property from the same three backgrounds;
it is not a new background axiom or a hypothesis in the final raw-input entry.
-/

@[expose] public section
open Set Metric Filter Polynomial
open scoped Topology ContDiff Manifold BoundedContinuousFunction
namespace Ueda.Extension
noncomputable section

/-- Strengthen the Round14 witness construction by retaining the precise
    annular access needed for selecting compatible regular charts. -/
theorem exists_collarReadyBoundarySurfacePatch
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
      ({x | s x = 0} ∩ closure P.domain ⊆ closure P.center) ∧
      (∀ x ∈ closure P.domain, s x = 0 → x ∉ P.innerDomain → P.CollarAccessAt x) := by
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
  refine ⟨P, ?_, (hK.image_of_continuousOn hf).of_isClosed_subset isClosed_closure hcl, ?_, ?_⟩
  · exact hcl.trans (image_subset_iff.mpr hfO)
  · change {x | s x = 0} ∩ closure P.domain ⊆ closure {x | x ∈ P.domain ∧ s x = 0}
    rw [hdomain]
    exact boundary_trace_image_of_compact_container f s hAK hK hf hplane

  · intro x hx hxzero hxout
    obtain ⟨z, hz, rfl⟩ := hcl hx
    have hsz : S z = 0 := hxzero
    have hzouter := hKouter hz
    have hroot : (coefficientPolynomial Q₀.coefficient (Q₀.degree + 1) z.1).eval z.2 = 0 := by
      have hmul := (Q₀.factorization z hzouter).symm.trans hsz
      exact (mul_eq_zero.mp hmul).resolve_left (Q₀.unit_nonzero z hzouter)
    have hy : ‖z.2‖ < b / 2 :=
      hroots z.1 (closedBall_subset_closedBall har.le hz.1) z.2 hroot
    have hyb : z.2 ∈ ball (0 : ℂ) b := by
      simpa only [mem_ball, dist_zero_right] using hy.trans (half_lt_self hb)
    have hchart : f z ∈ (centeredSurfaceChart p).source :=
      (centeredSurfaceChart p).map_target (hLK hz)
    have hadapt : P.toAdapted (f z) = z := by
      change Q₀.coordinateChange.symm
        (centeredSurfaceChart p ((centeredSurfaceChart p).symm (Q₀.coordinateChange z))) = z
      rw [(centeredSurfaceChart p).right_inv (hLK hz), Q₀.coordinateChange.symm_apply_apply]
    have hnot : z.1 ∉ ball (0 : ℂ) a₁ := by
      intro hi
      apply hxout
      refine ⟨hchart, ?_⟩
      change centeredSurfaceChart p ((centeredSurfaceChart p).symm (Q₀.coordinateChange z)) ∈
        Q₀.coordinateChange '' planePolydisc a₁ b
      rw [(centeredSurfaceChart p).right_inv (hLK hz)]
      exact ⟨z, ⟨hi, hyb⟩, rfl⟩
    refine ⟨hchart, ?_⟩
    rw [hadapt]
    change z ∈ closedRootCollar S a₀ outer (b / 2)
    refine ⟨hsz, ⟨⟨closedBall_subset_closedBall hao.le hz.1, ?_⟩, ?_⟩⟩
    · exact fun hi => hnot (ball_subset_ball ha₀₁.le hi)
    · simpa only [mem_closedBall, dist_zero_right] using hy.le


section Families
variable {X J : Type*} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]

/-- Output certificate. Its existence is proved below from ordinary local
    equations; it is not added to the accepted background list. -/
structure CollarReadyTracedFamily (p : J → X) (s : J → X → ℂ) (O : J → Set X) where
  traced : TracedSingularPatchFamily p s O
  access : ∀ j x, x ∈ closure (traced.family.patch j).domain →
    s j x = 0 → x ∉ (traced.family.patch j).innerDomain →
      (traced.family.patch j).CollarAccessAt x

/-- Match the exact set used by the compact-complement construction. -/
theorem CollarReadyTracedFamily.outside_access
    {p : J → X} {s : J → X → ℂ} {O : J → Set X}
    (F : CollarReadyTracedFamily p s O) (C : Set X)
    (hzero : ∀ j, ∀ x ∈ O j, s j x = 0 ↔ x ∈ C) :
    ∀ x ∈ F.traced.family.outside C, ∀ j,
      x ∈ closure (F.traced.family.patch j).domain →
        (F.traced.family.patch j).CollarAccessAt x := by
  intro x hx j hxj
  apply F.access j x hxj
  · exact (hzero j x (F.traced.family.closure_subordinate j hxj)).mpr hx.1
  · intro hi
    exact hx.2 (mem_iUnion.mpr ⟨j, hi⟩)

/-- Simultaneously choose trace-rich and collar-ready singular patches. The
    old finite separation and common constants are reused, not postulated. -/
theorem exists_collarReadyTracedFamily
    (hStein : Ueda.Background.PolydiscSteinExtension)
    (hPrep : Ueda.Background.PlaneWeierstrassPreparation)
    (hSimple : Ueda.Background.ReducedWeierstrassSimpleFibres)
    (p : J → X) (hp : Function.Injective p) (O : J → Set X)
    (hO : ∀ j, IsOpen (O j)) (hpO : ∀ j, p j ∈ O j) (s : J → X → ℂ)
    (hs : ∀ j, AnalyticOnNhd ℂ (surfaceEquationInChart (p j) (s j))
      (surfaceChartDomain (p j) (O j)))
    (hs0 : ∀ j, s j (p j) = 0)
    (hred : ∀ j, NoRepeatedAnalyticFactorAt (surfaceEquationInChart (p j) (s j)) 0) :
    Nonempty (CollarReadyTracedFamily p s O) := by
  classical
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (ℂ × ℂ) X
  obtain ⟨U, hU, hdis⟩ := Ueda.Cover.exists_disjoint_open_containers p hp O hO hpO
  have hlocal (j : J) : ∃ P : LocalSurfacePatch (p j) (s j),
      closure P.domain ⊆ U j ∧ IsCompact (closure P.domain) ∧
      ({x | s j x = 0} ∩ closure P.domain ⊆ closure P.center) ∧
      (∀ x ∈ closure P.domain, s j x = 0 → x ∉ P.innerDomain → P.CollarAccessAt x) := by
    apply exists_collarReadyBoundarySurfacePatch hStein hPrep hSimple (p j)
      (U j) (hU j).1 (hU j).2.1 (s j)
    · exact (hs j).mono (surfaceChartDomain_mono (p j)
        (subset_closure.trans (hU j).2.2))
    · exact hs0 j
    · exact hred j
  choose P hP using hlocal
  obtain ⟨D, hD, hbound⟩ := Ueda.Cover.exists_common_bound_ge_one
    (fun j => (P j).factor) (fun j => (P j).factor_pos.le)
  obtain ⟨η, hη, hwidth⟩ := Ueda.Cover.exists_common_positive_width
    (fun j => (P j).width) (fun j => (P j).width_pos)
  let F : FiniteSingularPatchFamily p s O := {
    patch := P
    closure_subordinate := fun j => (hP j).1.trans (subset_closure.trans (hU j).2.2)
    separated_closures := fun i j hij => (hdis hij).mono
      ((hP i).1.trans subset_closure) ((hP j).1.trans subset_closure)
    bound := D
    one_le_bound := hD
    factor_le := hbound
    collarWidth := η
    collarWidth_pos := hη
    collarWidth_lt := hwidth
  }
  let T : TracedSingularPatchFamily p s O :=
    ⟨F, fun j => (hP j).2.1, fun j => (hP j).2.2.1⟩
  exact ⟨⟨T, fun j => (hP j).2.2.2⟩⟩

end Families
end
end Ueda.Extension
