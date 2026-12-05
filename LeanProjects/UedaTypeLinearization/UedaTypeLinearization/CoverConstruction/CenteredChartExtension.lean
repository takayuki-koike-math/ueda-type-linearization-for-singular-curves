module

public import UedaTypeLinearization.CoverConstruction.SurfaceSectionTransport
public import UedaTypeLinearization.LocalExtension.ReducedEquationExtension
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Center the actual surface chart and transport the verified local construction

Round12: NEW, NOT COMPILED at delivery.
A preferred chart is translated so that p is sent to 0. Its C-infinity complex
regularity and that of its inverse follow from the existing manifold atlas.
The INPUT concerning the equation is explicitly analytic in these coordinates
and has NoRepeatedAnalyticFactorAt at 0. We do not pretend that these are
already derived from a separately defined reduced analytic structure sheaf.

The output LocalSurfacePatch stores data actually obtained by the Round11
construction and by chart pullback. Its existence is not a background field.
-/

@[expose] public section

open Set Metric Filter
open scoped Topology ContDiff Manifold BoundedContinuousFunction

namespace Ueda.Extension

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]

/-- The preferred chart, centered by subtraction of its value at p. -/
def centeredSurfaceChart (p : X) : OpenPartialHomeomorph X (ℂ × ℂ) := by
  let e := chartAt (ℂ × ℂ) p
  exact {
    toFun := fun x => e x - e p
    invFun := fun z => e.symm (z + e p)
    source := e.source
    target := {z | z + e p ∈ e.target}
    map_source' := by
      intro x hx
      simpa only [Set.mem_ofPred_eq, sub_add_cancel] using e.map_source hx
    map_target' := by
      intro z hz
      exact e.map_target hz
    left_inv' := by
      intro x hx
      simpa only [sub_add_cancel] using e.left_inv hx
    right_inv' := by
      intro z hz
      change e (e.symm (z + e p)) - e p = z
      rw [e.right_inv hz]
      abel
    open_source := e.open_source
    open_target := e.open_target.preimage (continuous_id.add continuous_const)
    continuousOn_toFun := e.continuousOn.sub continuousOn_const
    continuousOn_invFun := e.continuousOn_symm.comp
      (continuous_id.add continuous_const).continuousOn (fun _ hz => hz)
  }

@[simp] theorem centeredSurfaceChart_apply (p x : X) :
    centeredSurfaceChart p x = chartAt (ℂ × ℂ) p x - chartAt (ℂ × ℂ) p p := rfl

@[simp] theorem centeredSurfaceChart_symm_apply (p : X) (z : ℂ × ℂ) :
    (centeredSurfaceChart p).symm z =
      (chartAt (ℂ × ℂ) p).symm (z + chartAt (ℂ × ℂ) p p) := rfl

@[simp] theorem centeredSurfaceChart_center (p : X) : centeredSurfaceChart p p = 0 := by
  simp only [centeredSurfaceChart_apply, sub_self]

theorem centeredSurfaceChart_center_mem_source (p : X) :
    p ∈ (centeredSurfaceChart p).source := mem_chart_source (ℂ × ℂ) p

theorem centeredSurfaceChart_zero_mem_target (p : X) :
    (0 : ℂ × ℂ) ∈ (centeredSurfaceChart p).target := by
  simpa only [centeredSurfaceChart_center] using
    (centeredSurfaceChart p).map_source (centeredSurfaceChart_center_mem_source p)

@[simp] theorem centeredSurfaceChart_inverse_zero (p : X) :
    (centeredSurfaceChart p).symm 0 = p := by
  simpa only [centeredSurfaceChart_center] using
    (centeredSurfaceChart p).left_inv (centeredSurfaceChart_center_mem_source p)

variable [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

theorem contMDiffOn_centeredSurfaceChart (p : X) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
      (centeredSurfaceChart p) (centeredSurfaceChart p).source := by
  change ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
    (fun x => chartAt (ℂ × ℂ) p x - chartAt (ℂ × ℂ) p p) (chartAt (ℂ × ℂ) p).source
  exact contMDiffOn_chart.sub contMDiffOn_const

theorem contMDiffOn_centeredSurfaceChart_symm (p : X) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
      (centeredSurfaceChart p).symm (centeredSurfaceChart p).target := by
  change ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
    (fun z => (chartAt (ℂ × ℂ) p).symm (z + chartAt (ℂ × ℂ) p p))
    {z | z + chartAt (ℂ × ℂ) p p ∈ (chartAt (ℂ × ℂ) p).target}
  exact contMDiffOn_chart_symm.comp
    ((contMDiff_id.add contMDiff_const).contMDiffOn) (fun _ hz => hz)

/-- Coordinate representation of the PRESCRIBED equation, not a new generator. -/
def surfaceEquationInChart (p : X) (s : X → ℂ) : ℂ × ℂ → ℂ :=
  fun z => s ((centeredSurfaceChart p).symm z)

/-- The coordinate domain of an ambient neighborhood. -/
def surfaceChartDomain (p : X) (O : Set X) : Set (ℂ × ℂ) :=
  (centeredSurfaceChart p).target ∩ (centeredSurfaceChart p).symm ⁻¹' O

theorem isOpen_surfaceChartDomain (p : X) {O : Set X} (hO : IsOpen O) :
    IsOpen (surfaceChartDomain p O) :=
  (centeredSurfaceChart p).isOpen_inter_preimage_symm hO

theorem zero_mem_surfaceChartDomain (p : X) {O : Set X} (hpO : p ∈ O) :
    (0 : ℂ × ℂ) ∈ surfaceChartDomain p O := by
  exact ⟨centeredSurfaceChart_zero_mem_target p, by simpa using hpO⟩

theorem surfaceChartDomain_mono (p : X) {O U : Set X} (hOU : O ⊆ U) :
    surfaceChartDomain p O ⊆ surfaceChartDomain p U :=
  fun _ hx => ⟨hx.1, hOU hx.2⟩

/-- Lift an open coordinate domain without relying on values of the chart
outside its source. -/
def surfaceChartLift (p : X) (V : Set (ℂ × ℂ)) : Set X :=
  (centeredSurfaceChart p).source ∩ (centeredSurfaceChart p) ⁻¹' V

def surfaceEquationCenter (s : X → ℂ) (V : Set X) : Set X :=
  {x | x ∈ V ∧ s x = 0}

theorem isOpen_surfaceChartLift (p : X) {V : Set (ℂ × ℂ)} (hV : IsOpen V) :
    IsOpen (surfaceChartLift p V) := (centeredSurfaceChart p).isOpen_inter_preimage hV

theorem center_mem_surfaceChartLift (p : X) {V : Set (ℂ × ℂ)}
    (h0 : (0 : ℂ × ℂ) ∈ V) : p ∈ surfaceChartLift p V := by
  exact ⟨centeredSurfaceChart_center_mem_source p, by simpa using h0⟩

theorem surfaceChartLift_subset (p : X) {V : Set (ℂ × ℂ)} {O : Set X}
    (hV : V ⊆ surfaceChartDomain p O) : surfaceChartLift p V ⊆ O := by
  intro x hx
  have hh := (hV hx.2).2
  change (centeredSurfaceChart p).symm (centeredSurfaceChart p x) ∈ O at hh
  rwa [(centeredSurfaceChart p).left_inv hx.1] at hh

/-- The plane extension is transported to actual surface sections with the
same bound. Pointwise equality is checked at every point of the lifted center. -/
theorem exists_surface_extension_of_coordinate_extension
    (p : X) (s : X → ℂ) (V : Set (ℂ × ℂ))
    (hV : V ⊆ (centeredSurfaceChart p).target) (D : ℝ) (hD : 0 ≤ D)
    (E : ↥(boundedHolomorphicSections {z | z ∈ V ∧ surfaceEquationInChart p s z = 0})
      →L[ℂ] ↥(boundedHolomorphicSections V))
    (hE : ‖E‖ ≤ D)
    (hres : ∀ f, ∀ z : ↥{z | z ∈ V ∧ surfaceEquationInChart p s z = 0},
      (E f).val ⟨z.val, z.property.1⟩ = f.val z) :
    ∃ E' : ↥(surfaceBoundedHolomorphicSections
        (surfaceEquationCenter s (surfaceChartLift p V))) →L[ℂ]
        ↥(surfaceBoundedHolomorphicSections (surfaceChartLift p V)),
      ‖E'‖ ≤ D ∧ ∀ f, ∀ z : ↥(surfaceEquationCenter s (surfaceChartLift p V)),
        (E' f).val ⟨z.val, z.property.1⟩ = f.val z := by
  let e := centeredSurfaceChart p
  have hSf : MapsTo e (surfaceEquationCenter s (surfaceChartLift p V))
      {z | z ∈ V ∧ surfaceEquationInChart p s z = 0} := by
    intro x hx
    refine ⟨hx.1.2, ?_⟩
    change s (e.symm (e x)) = 0
    rw [e.left_inv hx.1.1]
    exact hx.2
  have hSb : MapsTo e.symm {z | z ∈ V ∧ surfaceEquationInChart p s z = 0}
      (surfaceEquationCenter s (surfaceChartLift p V)) := by
    intro z hz
    refine ⟨⟨e.map_target (hV hz.1), ?_⟩, hz.2⟩
    change e (e.symm z) ∈ V
    rw [e.right_inv (hV hz.1)]
    exact hz.1
  have hVf : MapsTo e (surfaceChartLift p V) V := fun _ hx => hx.2
  -- The plane specialization has exactly the old carrier predicate.
  let E0 : ↥(surfaceBoundedHolomorphicSections
      {z | z ∈ V ∧ surfaceEquationInChart p s z = 0}) →L[ℂ]
      ↥(surfaceBoundedHolomorphicSections V) := E
  exact exists_boundedLinear_extension_of_surface_chart e
    (contMDiffOn_centeredSurfaceChart p) (contMDiffOn_centeredSurfaceChart_symm p)
    {z | z ∈ V ∧ surfaceEquationInChart p s z = 0} V
    (surfaceEquationCenter s (surfaceChartLift p V)) (surfaceChartLift p V)
    (fun _ hz => hz.1) (fun _ hz => hz.1) hV (fun _ hz => hz.1)
    hSf hSb hVf D hD E0 hE hres

/-- OUTPUT of the local construction on a surface. This structure is not an
assumption in the existence theorem. It retains the prepared model so that
all collar graphs refer to the same original equation and same fixed domains. -/
structure LocalSurfacePatch (p : X) (s : X → ℂ) where
  center_zero : s p = 0
  coordinateDomain : Set (ℂ × ℂ)
  coordinate_open : IsOpen coordinateDomain
  coordinate_zero : (0 : ℂ × ℂ) ∈ coordinateDomain
  coordinate_subset : coordinateDomain ⊆ (centeredSurfaceChart p).target
  preparation : PlanePreparation (surfaceEquationInChart p s) coordinateDomain
  outerRadius : ℝ
  outer_pos : 0 < outerRadius
  outer_lt : outerRadius < preparation.baseRadius
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt : radius < outerRadius
  innerRadius : ℝ
  inner_pos : 0 < innerRadius
  inner_lt : innerRadius < radius
  collarInnerRadius : ℝ
  collarInner_pos : 0 < collarInnerRadius
  collarInner_lt : collarInnerRadius < innerRadius
  factor : ℝ
  factor_pos : 0 < factor
  extension : ↥(surfaceBoundedHolomorphicSections
      (surfaceEquationCenter s (surfaceChartLift p (preparation.originalDomain radius))))
      →L[ℂ] ↥(surfaceBoundedHolomorphicSections
        (surfaceChartLift p (preparation.originalDomain radius)))
  norm_extension : ‖extension‖ ≤ factor
  restriction : ∀ f, ∀ z : ↥(surfaceEquationCenter s
      (surfaceChartLift p (preparation.originalDomain radius))),
    (extension f).val ⟨z.val, z.property.1⟩ = f.val z
  width : ℝ
  width_pos : 0 < width
  branches : ∀ q ∈ closedRootCollar
      (fun z => surfaceEquationInChart p s (preparation.coordinateChange z))
      collarInnerRadius outerRadius (preparation.fiberRadius / 2),
    ∃ B : TransverseInverseBranch
        (fun z => surfaceEquationInChart p s (preparation.coordinateChange z))
        (planePolydisc preparation.baseRadius preparation.fiberRadius) q,
      B.transverseRadius = width

namespace LocalSurfacePatch

variable {p : X} {s : X → ℂ}

def domain (P : LocalSurfacePatch p s) : Set X :=
  surfaceChartLift p (P.preparation.originalDomain P.radius)

def innerDomain (P : LocalSurfacePatch p s) : Set X :=
  surfaceChartLift p (P.preparation.originalDomain P.innerRadius)

def center (P : LocalSurfacePatch p s) : Set X := surfaceEquationCenter s P.domain

theorem domain_open (P : LocalSurfacePatch p s) : IsOpen P.domain :=
  isOpen_surfaceChartLift p (P.preparation.isOpen_originalDomain _)

theorem center_mem_domain (P : LocalSurfacePatch p s) : p ∈ P.domain :=
  center_mem_surfaceChartLift p (P.preparation.zero_mem_originalDomain P.radius_pos)

theorem center_mem_center (P : LocalSurfacePatch p s) : p ∈ P.center :=
  ⟨P.center_mem_domain, P.center_zero⟩

theorem innerDomain_open (P : LocalSurfacePatch p s) : IsOpen P.innerDomain :=
  isOpen_surfaceChartLift p (P.preparation.isOpen_originalDomain _)

theorem center_mem_innerDomain (P : LocalSurfacePatch p s) : p ∈ P.innerDomain :=
  center_mem_surfaceChartLift p (P.preparation.zero_mem_originalDomain P.inner_pos)

theorem innerDomain_subset (P : LocalSurfacePatch p s) : P.innerDomain ⊆ P.domain := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  rcases hx.2 with ⟨z, hz, heq⟩
  exact ⟨z, ⟨ball_subset_ball P.inner_lt.le hz.1, hz.2⟩, heq⟩

/-- A collar graph in adapted coordinates is a graph for the ORIGINAL equation
on the surface. Its point lies in the same domain as the extension operator. -/
theorem lifted_collar_graph (P : LocalSurfacePatch p s) {q z : ℂ × ℂ}
    (B : TransverseInverseBranch
      (fun w => surfaceEquationInChart p s (P.preparation.coordinateChange w))
      (planePolydisc P.preparation.baseRadius P.preparation.fiberRadius) q)
    (hz : z ∈ B.targetBox) (hza : z.1 ∈ ball (0 : ℂ) P.radius) :
    let x := (centeredSurfaceChart p).symm
      (P.preparation.coordinateChange (z.1, B.Y z))
    x ∈ P.domain ∧ s x = z.2 := by
  let w := P.preparation.coordinateChange (z.1, B.Y z)
  have hw : w ∈ P.preparation.originalDomain P.radius :=
    P.preparation.original_inverse_graph_mem_smaller B hz hza
  have hW : w ∈ P.coordinateDomain :=
    P.preparation.originalDomain_subset (P.radius_lt.trans P.outer_lt).le hw
  have htarget := P.coordinate_subset hW
  refine ⟨⟨(centeredSurfaceChart p).map_target htarget, ?_⟩, ?_⟩
  · change centeredSurfaceChart p ((centeredSurfaceChart p).symm w) ∈
      P.preparation.originalDomain P.radius
    rwa [(centeredSurfaceChart p).right_inv htarget]
  · exact B.inverse_equation hz

/-- Closed transverse discs use strict inequality with the selected width. -/
theorem lifted_closed_collar_graph (P : LocalSurfacePatch p s) {q : ℂ × ℂ}
    (B : TransverseInverseBranch
      (fun w => surfaceEquationInChart p s (P.preparation.coordinateChange w))
      (planePolydisc P.preparation.baseRadius P.preparation.fiberRadius) q)
    {η : ℝ} (hη : η < B.transverseRadius) {z w : ℂ}
    (hz : z ∈ ball q.1 B.horizontalRadius) (hza : z ∈ ball (0 : ℂ) P.radius)
    (hw : w ∈ closedBall (0 : ℂ) η) :
    let x := (centeredSurfaceChart p).symm (P.preparation.coordinateChange (z, B.Y (z, w)))
    x ∈ P.domain ∧ s x = w := by
  exact P.lifted_collar_graph (z := (z, w)) B
    ⟨hz, (closedBall_subset_ball hη) hw⟩ hza

end LocalSurfacePatch

/-- Construct a genuine local surface patch inside a prescribed neighborhood.
Analyticity/reducedness concern the original equation in the ACTUAL centered
chart, not the existence of estimates or a prepared model. -/
theorem exists_localSurfacePatch
    (hStein : Ueda.Background.PolydiscSteinExtension)
    (hPrep : Ueda.Background.PlaneWeierstrassPreparation)
    (hSimple : Ueda.Background.ReducedWeierstrassSimpleFibres)
    (p : X) (O : Set X) (hO : IsOpen O) (hpO : p ∈ O) (s : X → ℂ)
    (hs : AnalyticOnNhd ℂ (surfaceEquationInChart p s) (surfaceChartDomain p O))
    (hs0 : s p = 0) (hred : NoRepeatedAnalyticFactorAt (surfaceEquationInChart p s) 0) :
    ∃ P : LocalSurfacePatch p s, P.domain ⊆ O := by
  let Ω := surfaceChartDomain p O
  have hΩ := isOpen_surfaceChartDomain p hO
  have h0 := zero_mem_surfaceChartDomain p hpO
  have hs00 : surfaceEquationInChart p s 0 = 0 := by
    simpa only [surfaceEquationInChart, centeredSurfaceChart_inverse_zero] using hs0
  obtain ⟨Q, aPlus, haPlus, haR, hlocal⟩ :=
    exists_local_extension_and_collar_of_reduced_equation
      hStein hPrep hSimple Ω hΩ h0 (surfaceEquationInChart p s) hs hs00 hred
  let a := aPlus / 2
  let a1 := a / 2
  let a0 := a1 / 2
  have ha : 0 < a := half_pos haPlus
  have haa : a < aPlus := half_lt_self haPlus
  have ha1 : 0 < a1 := half_pos ha
  have ha1a : a1 < a := half_lt_self ha
  have ha0 : 0 < a0 := half_pos ha1
  have ha01 : a0 < a1 := half_lt_self ha1
  obtain ⟨hV, h0V, hVΩ, D, hD, E, hE, hres, hcollar⟩ := hlocal a ha haa
  obtain ⟨E', hE', hres'⟩ := exists_surface_extension_of_coordinate_extension p s
    (Q.originalDomain a) (hVΩ.trans inter_subset_left) D hD.le E hE hres
  obtain ⟨ε, hε, hbranches⟩ := hcollar a0 ha0 (ha01.trans ha1a)
  let P : LocalSurfacePatch p s := {
    center_zero := hs0
    coordinateDomain := Ω
    coordinate_open := hΩ
    coordinate_zero := h0
    coordinate_subset := inter_subset_left
    preparation := Q
    outerRadius := aPlus
    outer_pos := haPlus
    outer_lt := haR
    radius := a
    radius_pos := ha
    radius_lt := haa
    innerRadius := a1
    inner_pos := ha1
    inner_lt := ha1a
    collarInnerRadius := a0
    collarInner_pos := ha0
    collarInner_lt := ha01
    factor := D
    factor_pos := hD
    extension := E'
    norm_extension := hE'
    restriction := hres'
    width := ε
    width_pos := hε
    branches := hbranches
  }
  exact ⟨P, surfaceChartLift_subset p hVΩ⟩

end
end Ueda.Extension
