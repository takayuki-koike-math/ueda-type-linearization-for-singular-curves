module

public import UedaTypeLinearization.CoverConstruction.BoundaryControlledSurfacePatch
public import UedaTypeLinearization.CoverConstruction.FiniteSingularPatches

/-!
# Finite singular patches with a proved boundary trace

Round14: UNCOMPILED new scripts. This is a strengthened OUTPUT, constructed
from the same three registered backgrounds and original local equations.
It does not assert trace for an arbitrary previously chosen family.
The margins are chosen before its domains, operators and common constants.
-/

@[expose] public section
open Set Metric
open scoped Topology ContDiff Manifold BoundedContinuousFunction
namespace Ueda.Extension
noncomputable section
variable {X J : Type*} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]

/-- A certificate about an actually constructed family. The existence theorem
below supplies the certificate; it is not an external analytic input. -/
structure TracedSingularPatchFamily (p : J → X) (s : J → X → ℂ) (O : J → Set X) where
  family : FiniteSingularPatchFamily p s O
  compact_closure : ∀ j, IsCompact (closure (family.patch j).domain)
  equation_trace : ∀ j, {x | s j x = 0} ∩ closure (family.patch j).domain ⊆
    closure (family.patch j).center

/-- The center and boundary conditions in Round13 now follow from the
ordinary local zero-set equation on the prescribed neighborhood. -/
theorem TracedSingularPatchFamily.center_and_trace
    {p : J → X} {s : J → X → ℂ} {O : J → Set X}
    (F : TracedSingularPatchFamily p s O) (C : Set X)
    (hzero : ∀ j, ∀ x ∈ O j, s j x = 0 ↔ x ∈ C) :
    (∀ j, (F.family.patch j).center = C ∩ (F.family.patch j).domain) ∧
    (∀ j, C ∩ closure (F.family.patch j).domain ⊆ closure (F.family.patch j).center) := by
  refine ⟨F.family.center_eq_inter C hzero, ?_⟩
  intro j x hx
  exact F.equation_trace j
    ⟨(hzero j x (F.family.closure_subordinate j hx.2)).mpr hx.1, hx.2⟩

/-- For a closed curve set the manuscript's full closure equality follows,
not just the direction needed for avoiding empty mixed intersections. -/
theorem TracedSingularPatchFamily.center_closure_eq
    {p : J → X} {s : J → X → ℂ} {O : J → Set X}
    (F : TracedSingularPatchFamily p s O) (C : Set X) (hC : IsClosed C)
    (hzero : ∀ j, ∀ x ∈ O j, s j x = 0 ↔ x ∈ C) (j : J) :
    closure (F.family.patch j).center = C ∩ closure (F.family.patch j).domain := by
  obtain ⟨hcenter, htrace⟩ := F.center_and_trace C hzero
  apply Set.Subset.antisymm
  · have hsub : (F.family.patch j).center ⊆ C := by
      rw [hcenter j]
      exact inter_subset_left
    intro x hx
    exact ⟨closure_minimal hsub hC hx,
      closure_mono (show (F.family.patch j).center ⊆ (F.family.patch j).domain from
        fun _ hz => hz.1) hx⟩
  · exact htrace j

/-- Build all domains with their compact closures and traces, then choose the
common extension bound and collar width. The old extension/collar results
are reused. No arbitrary-family trace premise occurs among the inputs. -/
theorem exists_tracedSingularPatchFamily
    (hStein : Ueda.Background.PolydiscSteinExtension)
    (hPrep : Ueda.Background.PlaneWeierstrassPreparation)
    (hSimple : Ueda.Background.ReducedWeierstrassSimpleFibres)
    (p : J → X) (hp : Function.Injective p) (O : J → Set X)
    (hO : ∀ j, IsOpen (O j)) (hpO : ∀ j, p j ∈ O j) (s : J → X → ℂ)
    (hs : ∀ j, AnalyticOnNhd ℂ (surfaceEquationInChart (p j) (s j))
      (surfaceChartDomain (p j) (O j)))
    (hs0 : ∀ j, s j (p j) = 0)
    (hred : ∀ j, NoRepeatedAnalyticFactorAt (surfaceEquationInChart (p j) (s j)) 0) :
    Nonempty (TracedSingularPatchFamily p s O) := by
  classical
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (ℂ × ℂ) X
  obtain ⟨U, hU, hdis⟩ := Ueda.Cover.exists_disjoint_open_containers p hp O hO hpO
  have hlocal (j : J) : ∃ P : LocalSurfacePatch (p j) (s j),
      closure P.domain ⊆ U j ∧ IsCompact (closure P.domain) ∧
      {x | s j x = 0} ∩ closure P.domain ⊆ closure P.center := by
    apply exists_boundaryControlledLocalSurfacePatch hStein hPrep hSimple (p j)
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
  exact ⟨⟨F, fun j => (hP j).2.1, fun j => (hP j).2.2⟩⟩

end
end Ueda.Extension
