module

public import UedaTypeLinearization.CoverConstruction.CollarReadySingularPatches
public import UedaTypeLinearization.CoverConstruction.MixedTargetTesting

/-!
# Finite mixed covers retaining actual branch origins and all-target testing

Round15: NEW, UNCOMPILED. The finite selection is over decorated charts so that
passing to a finite subcover does NOT forget the branch provenance. The final
entry has the same ordinary local-equation and off-marked-point regular-chart
inputs as Round14. It does not add collar access, compatible charts, a testing
radius, or a full cover to the background. These are constructed outputs.
The final result is still NOT a PreparedCover and is not the printed main theorem.
-/

@[expose] public section
open Set Metric
open scoped Topology ContDiff Manifold BoundedContinuousFunction
namespace Ueda.Extension
noncomputable section
variable {X J : Type*} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {p : J → X} {s : J → X → ℂ} {O : J → Set X} {C : Set X}

/-- Compactness selects the inner cover WITH its branch-origin proof. -/
theorem exists_finite_branch_compatible_mixedCover
    (F : TracedSingularPatchFamily p s O) (hC : IsCompact C)
    (hzero : ∀ j, ∀ x ∈ O j, s j x = 0 ↔ x ∈ C)
    (hlocal : ∀ x ∈ F.family.outside C, ∃ P : RegularProductChart C,
      x ∈ P.innerPatch.center ∧ RegularSingularCompatibility F.family P) :
    ∃ t : Finset {P : RegularProductChart C // RegularSingularCompatibility F.family P},
      Nonempty (MixedAmbientCover F.family (fun k : ↥t => k.val.val)) := by
  classical
  let I := {P : RegularProductChart C // RegularSingularCompatibility F.family P}
  have hcov : F.family.outside C ⊆ ⋃ q : I, q.val.innerPatch.domain := by
    intro x hx
    obtain ⟨P, hxP, hP⟩ := hlocal x hx
    exact mem_iUnion.mpr ⟨⟨P, hP⟩, hxP.2⟩
  obtain ⟨t, ht⟩ := (F.family.outside_compact hC).elim_finite_subcover
    (fun q : I => q.val.innerPatch.domain) (fun q => q.val.innerPatch.domain_open) hcov
  let R : ↥t → RegularProductChart C := fun k => k.val.val
  obtain ⟨hcenter, htrace⟩ := F.center_and_trace C hzero
  have hcover : C ⊆ ⋃ i, mixedInnerCenters F.family R i := by
    intro x hx
    rcases F.family.covered_by_inner_and_outside C hx with hsing | hreg
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hsing
      apply mem_iUnion.mpr
      refine ⟨Sum.inl j, ?_⟩
      change x ∈ (F.family.patch j).center
      rw [hcenter j]
      exact ⟨hx, (F.family.patch j).innerDomain_subset hj⟩
    · obtain ⟨q, hq⟩ := mem_iUnion.mp (ht hreg)
      obtain ⟨hqt, hxq⟩ := mem_iUnion.mp hq
      exact mem_iUnion.mpr ⟨Sum.inr (⟨q, hqt⟩ : ↥t), hx, hxq⟩
  refine ⟨t, exists_mixedAmbientCover F.family R hcenter hcover ?_⟩
  intro k
  exact regularCenterAvoidance_of_boundary_trace F.family hcenter htrace (R k)

/-- A constructed collar-ready family supplies the local access input.
    Arbitrary regular-coordinate availability is needed only away from the
    singular neighborhoods; near them the actual old branches are used. -/
theorem CollarReadyTracedFamily.exists_mixedCover_with_all_testing
    (F : CollarReadyTracedFamily p s O) (hO : ∀ j, IsOpen (O j))
    (hC : IsCompact C)
    (hzero : ∀ j, ∀ x ∈ O j, s j x = 0 ↔ x ∈ C)
    (hlocal : ∀ x ∈ C \ Set.range p, ∃ P : RegularProductChart C, x ∈ P.center) :
    ∃ t : Finset {P : RegularProductChart C // RegularSingularCompatibility F.traced.family P},
      ∃ M : MixedAmbientCover F.traced.family (fun k : ↥t => k.val.val),
        ∃ η : ℝ, 0 < η ∧ η < M.width ∧ η < F.traced.family.collarWidth ∧
          ∀ (j : ↥t) (i : J ⊕ ↥t) (x : X),
            x ∈ M.center (Sum.inr j) ∩ M.shrinking.star i →
            ∀ w ∈ closedBall (0 : ℂ) η,
              j.val.val.chart.symm ((j.val.val.chart x).1, w) ∈
                M.domain (Sum.inr j) ∩ M.domain i := by
  have haway : ∀ x ∈ F.traced.family.outside C,
      (∀ j, x ∉ closure (F.traced.family.patch j).domain) →
      ∃ P : RegularProductChart C, x ∈ P.center := by
    intro x hx _haway
    apply hlocal x
    refine ⟨hx.1, ?_⟩
    intro hrange
    exact Set.disjoint_left.mp (F.traced.family.outside_avoids_centers C) hx hrange
  have hchoices := exists_pointwise_compatible_regular_chart F.traced.family hO hzero
    (F.outside_access C hzero) haway
  obtain ⟨t, ⟨M⟩⟩ := exists_finite_branch_compatible_mixedCover F.traced hC hzero hchoices
  exact ⟨t, M, M.exists_common_testing_on_center_star (fun j => j.val.property)⟩

/-- Raw local data -> a newly constructed finite family -> a fixed mixed
    cover -> a single all-target testing radius. In particular htrace,
    CollarAccessAt and RegularSingularCompatibility are NOT input hypotheses.
    Only the same three classical backgrounds used in Round14 are accepted.
    The remaining hzero/hlocal/geometric-model obligations are not hidden. -/
theorem exists_mixedCover_with_derived_boundary_and_all_testing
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
    ∃ F : CollarReadyTracedFamily p s O,
      ∃ t : Finset {P : RegularProductChart C // RegularSingularCompatibility F.traced.family P},
        ∃ M : MixedAmbientCover F.traced.family (fun k : ↥t => k.val.val),
          ∃ η : ℝ, 0 < η ∧ η < M.width ∧ η < F.traced.family.collarWidth ∧
            ∀ (j : ↥t) (i : J ⊕ ↥t) (x : X),
              x ∈ M.center (Sum.inr j) ∩ M.shrinking.star i →
              ∀ w ∈ closedBall (0 : ℂ) η,
                j.val.val.chart.symm ((j.val.val.chart x).1, w) ∈
                  M.domain (Sum.inr j) ∩ M.domain i := by
  obtain ⟨F⟩ := exists_collarReadyTracedFamily hStein hPrep hSimple p hp O hO hpO s hs hs0 hred
  obtain ⟨t, M, hη⟩ := F.exists_mixedCover_with_all_testing hO hC hzero hlocal
  exact ⟨F, t, M, hη⟩

end
end Ueda.Extension
