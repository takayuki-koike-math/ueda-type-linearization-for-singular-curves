module

public import UedaTypeLinearization.CoverConstruction.FiniteSeparatedNeighborhoods
public import UedaTypeLinearization.CoverConstruction.CenteredChartExtension

/-!
# Simultaneous finite singular patches, uniform bounds and collar widths

Round12: NEW, NOT COMPILED at delivery.
This constructs the singular-patch stage of manuscript §5.1.1 from a finite
list of distinct centers and concrete reduced equations in actual centered
surface charts. The same domains and operators are chosen before ANY input
function. No prepared patches, separated domains, common D or width are
assumed. Empty index types are allowed.

This does NOT produce the regular patches, the matching intersection nerves,
the ideal-generating/flat-frame interfaces, or all Conditions I--V.
-/

@[expose] public section

open Set Metric
open scoped Topology ContDiff Manifold BoundedContinuousFunction

namespace Ueda.Extension

noncomputable section

variable {X J : Type*} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]

/-- OUTPUT of the finite construction; not an input to its existence theorem.
The data retain the original equation, actual operators and prepared collars. -/
structure FiniteSingularPatchFamily (p : J → X) (s : J → X → ℂ) (O : J → Set X) where
  patch : ∀ j, LocalSurfacePatch (p j) (s j)
  closure_subordinate : ∀ j, closure (patch j).domain ⊆ O j
  separated_closures : Pairwise (fun i j => Disjoint (closure (patch i).domain)
    (closure (patch j).domain))
  bound : ℝ
  one_le_bound : 1 ≤ bound
  factor_le : ∀ j, (patch j).factor ≤ bound
  collarWidth : ℝ
  collarWidth_pos : 0 < collarWidth
  collarWidth_lt : ∀ j, collarWidth < (patch j).width

namespace FiniteSingularPatchFamily

variable {p : J → X} {s : J → X → ℂ} {O : J → Set X}

theorem domain_subset (F : FiniteSingularPatchFamily p s O) (j : J) :
    (F.patch j).domain ⊆ O j := subset_closure.trans (F.closure_subordinate j)

theorem disjoint_domains (F : FiniteSingularPatchFamily p s O) :
    Pairwise (fun i j => Disjoint (F.patch i).domain (F.patch j).domain) := by
  intro i j hij
  exact (F.separated_closures hij).mono subset_closure subset_closure

theorem other_center_not_mem (F : FiniteSingularPatchFamily p s O) {i j : J}
    (hij : i ≠ j) : p i ∉ (F.patch j).domain := by
  intro hx
  exact Set.disjoint_left.mp (F.disjoint_domains hij) (F.patch i).center_mem_domain hx

/-- A common bound for the ACTUAL operators, with no dependence on f. -/
theorem norm_extension_le (F : FiniteSingularPatchFamily p s O) (j : J) :
    ‖(F.patch j).extension‖ ≤ F.bound :=
  (F.patch j).norm_extension.trans (F.factor_le j)

theorem norm_extension_apply_le (F : FiniteSingularPatchFamily p s O) (j : J)
    (f : ↥(surfaceBoundedHolomorphicSections (F.patch j).center)) :
    ‖(F.patch j).extension f‖ ≤ F.bound * ‖f‖ :=
  ((F.patch j).extension.le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (F.norm_extension_le j) (norm_nonneg f))

/-- The center is the prescribed curve set on the chosen domain, provided
ordinary local zero-set equations are supplied. This is not ideal generation. -/
theorem center_eq_inter (F : FiniteSingularPatchFamily p s O) (C : Set X)
    (hzero : ∀ j, ∀ x ∈ O j, s j x = 0 ↔ x ∈ C) (j : J) :
    (F.patch j).center = C ∩ (F.patch j).domain := by
  ext x
  constructor
  · intro hx
    exact ⟨(hzero j x (F.domain_subset j hx.1)).mp hx.2, hx.1⟩
  · intro hx
    exact ⟨hx.2, (hzero j x (F.domain_subset j hx.2)).mpr hx.1⟩

/-- A single positive transverse radius works for closed discs in ALL selected
collar branches, without changing any extension domain or operator. -/
theorem uniform_closed_collar_graph (F : FiniteSingularPatchFamily p s O) (j : J)
    {q : ℂ × ℂ}
    (B : TransverseInverseBranch
      (fun w => surfaceEquationInChart (p j) (s j) ((F.patch j).preparation.coordinateChange w))
      (planePolydisc (F.patch j).preparation.baseRadius (F.patch j).preparation.fiberRadius) q)
    (hB : B.transverseRadius = (F.patch j).width) {z w : ℂ}
    (hz : z ∈ ball q.1 B.horizontalRadius)
    (hza : z ∈ ball (0 : ℂ) (F.patch j).radius)
    (hw : w ∈ closedBall (0 : ℂ) F.collarWidth) :
    let x := (centeredSurfaceChart (p j)).symm
      ((F.patch j).preparation.coordinateChange (z, B.Y (z, w)))
    x ∈ (F.patch j).domain ∧ s j x = w := by
  apply (F.patch j).lifted_closed_collar_graph B _ hz hza hw
  rw [hB]
  exact F.collarWidth_lt j

/-- The actual remaining portion after removing the inner singular patches. -/
def outside (F : FiniteSingularPatchFamily p s O) (C : Set X) : Set X :=
  C \ ⋃ j, (F.patch j).innerDomain

theorem outside_compact (F : FiniteSingularPatchFamily p s O) {C : Set X}
    (hC : IsCompact C) : IsCompact (F.outside C) :=
  Ueda.Cover.isCompact_outside_inner hC (fun j => (F.patch j).innerDomain)
    (fun j => (F.patch j).innerDomain_open)

theorem outside_avoids_centers (F : FiniteSingularPatchFamily p s O) (C : Set X) :
    Disjoint (F.outside C) (Set.range p) :=
  Ueda.Cover.outside_inner_avoids_centers p (fun j => (F.patch j).innerDomain)
    (fun j => (F.patch j).center_mem_innerDomain)

/-- Explicitly separates the analytic singular-locus premise from the proved
finite-neighborhood construction. If the chosen points contain all singular
points, the compact outside part lies in the regular set. -/
theorem outside_subset_regular (F : FiniteSingularPatchFamily p s O)
    (C R : Set X) (hreg : C \ Set.range p ⊆ R) : F.outside C ⊆ R := by
  intro x hx
  apply hreg
  refine ⟨hx.1, ?_⟩
  intro hrange
  exact Set.disjoint_left.mp (F.outside_avoids_centers C) hx hrange

/-- The chosen inner domains and outside part retain every point of C.
The analytic construction of regular charts covering outside is still separate. -/
theorem covered_by_inner_and_outside (F : FiniteSingularPatchFamily p s O) (C : Set X) :
    C ⊆ (⋃ j, (F.patch j).innerDomain) ∪ F.outside C := by
  intro x hx
  by_cases hinner : x ∈ ⋃ j, (F.patch j).innerDomain
  · exact Or.inl hinner
  · exact Or.inr ⟨hx, hinner⟩

end FiniteSingularPatchFamily

/-- Construct all singular patches at once. No new classical inputs: only the
same three explicitly registered local background propositions are used.
The hypothesis hp is injectivity of the finite list of designated centers,
not an assumption of disjoint neighborhoods. Manifold charts are constructed
by centeredSurfaceChart, and regularity needed to shrink closures is derived
from local compactness of the C² model and Hausdorffness. -/
theorem exists_finiteSingularPatchFamily
    (hStein : Ueda.Background.PolydiscSteinExtension)
    (hPrep : Ueda.Background.PlaneWeierstrassPreparation)
    (hSimple : Ueda.Background.ReducedWeierstrassSimpleFibres)
    (p : J → X) (hp : Function.Injective p) (O : J → Set X)
    (hO : ∀ j, IsOpen (O j)) (hpO : ∀ j, p j ∈ O j) (s : J → X → ℂ)
    (hs : ∀ j, AnalyticOnNhd ℂ (surfaceEquationInChart (p j) (s j))
      (surfaceChartDomain (p j) (O j)))
    (hs0 : ∀ j, s j (p j) = 0)
    (hred : ∀ j, NoRepeatedAnalyticFactorAt (surfaceEquationInChart (p j) (s j)) 0) :
    Nonempty (FiniteSingularPatchFamily p s O) := by
  classical
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (ℂ × ℂ) X
  obtain ⟨U, hU, hdis⟩ := Ueda.Cover.exists_disjoint_open_containers p hp O hO hpO
  have hlocal (j : J) : ∃ P : LocalSurfacePatch (p j) (s j), P.domain ⊆ U j := by
    apply exists_localSurfacePatch hStein hPrep hSimple (p j) (U j)
      (hU j).1 (hU j).2.1 (s j)
    · exact (hs j).mono (surfaceChartDomain_mono (p j)
        (subset_closure.trans (hU j).2.2))
    · exact hs0 j
    · exact hred j
  choose P hP using hlocal
  obtain ⟨D, hD, hbound⟩ := Ueda.Cover.exists_common_bound_ge_one
    (fun j => (P j).factor) (fun j => (P j).factor_pos.le)
  obtain ⟨η, hη, hwidth⟩ := Ueda.Cover.exists_common_positive_width
    (fun j => (P j).width) (fun j => (P j).width_pos)
  exact ⟨{
    patch := P
    closure_subordinate := fun j => (closure_mono (hP j)).trans (hU j).2.2
    separated_closures := fun i j hij => (hdis hij).mono (closure_mono (hP i)) (closure_mono (hP j))
    bound := D
    one_le_bound := hD
    factor_le := hbound
    collarWidth := η
    collarWidth_pos := hη
    collarWidth_lt := hwidth
  }⟩

end
end Ueda.Extension
