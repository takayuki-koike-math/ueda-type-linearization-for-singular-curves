module

public import UedaTypeLinearization.CoverConstruction.TracedSingularPatches
public import UedaTypeLinearization.CoverConstruction.CoverExtensionBridge

/-!
# Feed the proved boundary trace into the verified mixed-cover construction

Round14: UNCOMPILED. The final existence theorem has no independent htrace
or hcenter assumption. It takes ordinary local equations for C in O_j and
pointwise regular product charts off the finite marked set. Such charts are
STILL an explicit geometric input; in particular frame/annular compatibility
and the singular-target part of Condition IV are not claimed here.
-/

@[expose] public section
open Set Metric
open scoped Topology ContDiff Manifold BoundedContinuousFunction
namespace Ueda.Extension
noncomputable section
variable {X J : Type*} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]

/-- A traced family discharges exactly the two set-theoretic singular-patch
premises at the old Round13 endpoint. The old shrinking and operators are
called, not reproved and not moved into background fields. -/
theorem TracedSingularPatchFamily.exists_mixedAmbientCover
    {p : J → X} {s : J → X → ℂ} {O : J → Set X}
    (F : TracedSingularPatchFamily p s O) (C : Set X) (hC : IsCompact C)
    (hzero : ∀ j, ∀ x ∈ O j, s j x = 0 ↔ x ∈ C)
    (hlocal : ∀ x ∈ C \ Set.range p, ∃ P : RegularProductChart C, x ∈ P.center) :
    ∃ t : Finset (RegularProductChart C),
      Nonempty (MixedAmbientCover F.family (fun k : ↥t => k.val)) := by
  obtain ⟨hcenter, htrace⟩ := F.center_and_trace C hzero
  apply exists_finite_mixedAmbientCover_of_boundary_trace F.family hC hcenter htrace
  intro x hx
  apply hlocal x
  refine ⟨hx.1, ?_⟩
  intro hrange
  exact Set.disjoint_left.mp (F.family.outside_avoids_centers C) hx hrange

/-- A finite mixed ambient cover from the ordinary finite local-equation
inputs plus regular-chart supply. Boundary traces, relative compactness of
singular domains, finite separation, common bounds, mixed shrinking and
extension operators are outputs. Whole Prop.5.1 and PreparedCover are NOT
conclusions of this theorem. -/
theorem exists_finite_mixedAmbientCover_with_derived_boundary
    (hStein : Ueda.Background.PolydiscSteinExtension)
    (hPrep : Ueda.Background.PlaneWeierstrassPreparation)
    (hSimple : Ueda.Background.ReducedWeierstrassSimpleFibres)
    (p : J → X) (hp : Function.Injective p) (O : J → Set X)
    (hO : ∀ j, IsOpen (O j)) (hpO : ∀ j, p j ∈ O j) (s : J → X → ℂ)
    (hs : ∀ j, AnalyticOnNhd ℂ (surfaceEquationInChart (p j) (s j))
      (surfaceChartDomain (p j) (O j)))
    (hs0 : ∀ j, s j (p j) = 0)
    (hred : ∀ j, NoRepeatedAnalyticFactorAt (surfaceEquationInChart (p j) (s j)) 0)
    (C : Set X) (hC : IsCompact C)
    (hzero : ∀ j, ∀ x ∈ O j, s j x = 0 ↔ x ∈ C)
    (hlocal : ∀ x ∈ C \ Set.range p, ∃ P : RegularProductChart C, x ∈ P.center) :
    ∃ F : TracedSingularPatchFamily p s O, ∃ t : Finset (RegularProductChart C),
      Nonempty (MixedAmbientCover F.family (fun k : ↥t => k.val)) := by
  obtain ⟨F⟩ := exists_tracedSingularPatchFamily hStein hPrep hSimple p hp O hO hpO s hs hs0 hred
  obtain ⟨t, hM⟩ := F.exists_mixedAmbientCover C hC hzero hlocal
  exact ⟨F, t, hM⟩

end
end Ueda.Extension
