module

public import UedaTypeLinearization.Background.ReducedCurveGeometry

/-! Translate the classical local inputs to the actual functions selected
from the prescribed conormal frames. Finite singular indexing and all
relabeling/analytic transport are proved, not background assumptions. -/

@[expose] public section
open Set Filter
open scoped Topology Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

theorem singularSet_finite (hSing : Background.ReducedCurveSingularLocus X)
    {C : Set X} (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C) :
    (singularSet C).Finite :=
  (hcompact.of_isClosed_subset (hSing C hC).1 (singularSet_subset C)).finite (hSing C hC).2

/-- The singular points themselves form a finite index set. In particular,
this does not impose a nonempty singular locus on a smooth curve. -/
@[instance_reducible] def singularFintype (hSing : Background.ReducedCurveSingularLocus X)
    {C : Set X} (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C) :
    Fintype ↥(singularSet C) := (singularSet_finite hSing hC hcompact).fintype

theorem singular_range (C : Set X) :
    Set.range (fun p : singularSet C => (p : X)) = singularSet C :=
  Subtype.range_coe

theorem regular_off_singular {C : Set X} {p : X}
    (hp : p ∈ C \ Set.range (fun q : singularSet C => (q : X))) : IsRegularAt C p := by
  rw [singular_range] at hp
  by_contra h
  exact hp.2 ⟨hp.1, h⟩

/-- Holomorphic manifold functions are analytic in the same centered
surface chart used by the singular construction. -/
theorem analytic_surfaceEquation (hAna : Background.PlaneHolomorphicAnalytic)
    (p : X) (V : Set X) (hV : IsOpen V)
    (f : X → ℂ) (hf : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f V) :
    AnalyticOnNhd ℂ (Extension.surfaceEquationInChart p f)
      (Extension.surfaceChartDomain p V) := by
  have h : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞
      (Extension.surfaceEquationInChart p f) (Extension.surfaceChartDomain p V) :=
    hf.comp ((Extension.contMDiffOn_centeredSurfaceChart_symm p).mono inter_subset_left)
      (fun _ hz => hz.2)
  exact hAna _ (Extension.isOpen_surfaceChartDomain p hV) _ h.contDiffOn

/-- Relabel only; this does not choose a different local equation. -/
def relabelRegularEquation (U : Λ → Set X) (f : Λ → X → ℂ) (a : Λ) (p : X)
    (D : Extension.PrescribedRegularEquation (fun _ : Unit => U a) (fun _ => f a) p) :
    Extension.PrescribedRegularEquation U f p where
  index := a
  chart := D.chart
  coordinateDomain := D.coordinateDomain
  coordinate_open := D.coordinate_open
  coordinate_subset := D.coordinate_subset
  point_source := D.point_source
  point_mem := D.point_mem
  forward_holomorphic := D.forward_holomorphic
  inverse_holomorphic := D.inverse_holomorphic
  equation_analytic := D.equation_analytic
  maps_to_auxiliary := D.maps_to_auxiliary
  vertical_nonzero := D.vertical_nonzero

variable {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {F : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}

theorem framedGenerator_reduced
    (hRed : Background.ReducedCurveGeneratorsReduced X) (hC : ReducedAnalyticCurve C)
    (A : Conormal.FramedAuxiliaryCover C p V hV F K)
    (k : K) (q : X) (hq : q ∈ C ∩ A.domain k) :
    Extension.NoRepeatedAnalyticFactorAt (Extension.surfaceEquationInChart q (A.func k)) 0 :=
  hRed C hC (A.domain k) (A.isOpen k) (A.func k) (A.holomorphic k) q hq (A.generates k q hq)

theorem framedGenerator_regularEquation
    (hJac : Background.RegularCurveGeneratorDerivative X)
    (A : Conormal.FramedAuxiliaryCover C p V hV F K)
    (q : X) (hq : q ∈ C) (hreg : IsRegularAt C q) :
    Nonempty (Extension.PrescribedRegularEquation A.domain A.func q) := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp (A.covers hq)
  obtain ⟨D⟩ := hJac C (A.domain k) (A.isOpen k) (A.func k) (A.holomorphic k) q
    ⟨hq, hk⟩ hreg (A.generates k q ⟨hq, hk⟩)
  exact ⟨relabelRegularEquation A.domain A.func k q D⟩

/-- From a compact reduced analytic curve to a finite cover of actual
defining functions inducing all the prescribed sheaf frames. The local
equations are supplied solely by the explicitly named classical fact. -/
theorem exists_geometric_framedAuxiliaryCover [T2Space X] [Fintype J]
    (hCartier : Background.ReducedCurveLocalEquations X)
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (p : J → X) (hp : Function.Injective p) (hpC : ∀ j, p j ∈ C)
    (V : Λ → Set X) (hV : ∀ a, IsOpen (V a)) (hcover : C ⊆ ⋃ a, V a)
    (F : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))) :
    ∃ t : Finset (Σ a : Λ, ↥(C ∩ V a)),
      Nonempty (Conormal.FramedAuxiliaryCover C p V hV F (J ⊕ ↥t)) :=
  Conormal.exists_finite_framedAuxiliaryCover C hcompact p hp hpC V hV hcover F (hCartier C hC)

end
end Ueda.Geometry
