module

public import UedaTypeLinearization.CoverConstruction.AdaptedRegularSelection
public import UedaTypeLinearization.CoverConstruction.CoverExtensionBridge

/-!
# Testing discs for regular AND singular targets on one fixed mixed cover

Round15: NEW, UNCOMPILED. This uses the actual branch-origin certificate;
it does not receive the desired disc inclusion as an assumption. The domains,
centers, stars, extensions, and D are held fixed. The old regular-target theorem
is reused verbatim. Empty index types are allowed.
-/

@[expose] public section
open Set Metric
open scoped Topology ContDiff Manifold BoundedContinuousFunction
namespace Ueda.Extension
noncomputable section
variable {X J K : Type*} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J] [Fintype K]
  {p : J → X} {s : J → X → ℂ} {O : J → Set X} {C : Set X}
  {F : FiniteSingularPatchFamily p s O} {R : K → RegularProductChart C}

namespace MixedAmbientCover

/-- A singular star is the UNCHANGED open singular center, not its closure.
    This matches the manuscript's mixed-target argument near the base boundary. -/
def singularTestingCenter (M : MixedAmbientCover F R) (j : K) (k : J) : Set X :=
  closure (M.shrinking.center (Sum.inr j)) ∩ (F.patch k).center

/-- Regular targets use the already proved compact star closure; singular
    targets use the actual singular center. Neither is silently enlarged. -/
def allTestingCenter (M : MixedAmbientCover F R) (j : K) : J ⊕ K → Set X :=
  Sum.elim (M.singularTestingCenter j) (M.regularTestingCenter j)

theorem regular_source_center_of_closure (M : MixedAmbientCover F R)
    (j : K) {x : X} (hx : x ∈ closure (M.shrinking.center (Sum.inr j))) :
    x ∈ (R j).center :=
  (R j).intermediate_center_subset
    ((M.shrinking.center_closure_subset_provisional j).1 hx)

/-- A genuine branch chart has normal coordinate s_k on every intersection
    with a singular center, even after witness-preserving shrinking. -/
theorem normal_eq_singular_on_center_intersection
    (M : MixedAmbientCover F R)
    (hcompatible : ∀ j, RegularSingularCompatibility F (R j))
    (j : K) (k : J) {x : X}
    (hx : x ∈ M.singularTestingCenter j k) : (R j).normalCoordinate x = s k x := by
  have hsource := M.regular_source_center_of_closure j hx.1
  have hcases : Disjoint (R j).center (F.patch k).center ∨
      Nonempty (SingularBranchOrigin (F.patch k) (R j)) := hcompatible j k
  exact Or.elim hcases
    (fun hd => (Set.disjoint_left.mp hd hsource hx.2).elim)
    (fun hOrigin => Nonempty.elim hOrigin
      (fun A => A.normal_coordinate hsource.2))

/-- The singular-target inclusion and original defining equation are derived
    from branch origin and the same-domain collar theorem. -/
theorem singular_target_closed_tube
    (M : MixedAmbientCover F R)
    (hcompatible : ∀ j, RegularSingularCompatibility F (R j))
    (j : K) (k : J) {η : ℝ} (hη : η < M.width) {x : X}
    (hx : x ∈ M.singularTestingCenter j k)
    {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) η) :
    (R j).chart.symm (((R j).chart x).1, w) ∈ M.domain (Sum.inl k) ∧
      s k ((R j).chart.symm (((R j).chart x).1, w)) = w := by
  have hsource := M.regular_source_center_of_closure j hx.1
  have hcases : Disjoint (R j).center (F.patch k).center ∨
      Nonempty (SingularBranchOrigin (F.patch k) (R j)) := hcompatible j k
  exact Or.elim hcases
    (fun hd => (Set.disjoint_left.mp hd hsource hx.2).elim)
    (fun hOrigin => Nonempty.elim hOrigin
      (fun A => A.closed_tube_mem_singular_domain
        (hη.trans (M.width_lt j)) hsource hx.2.1 hw))

/-- ONE radius serves all regular sources and both kinds of target. The
    same M occurs throughout; no extension domain/operator is reselected. -/
theorem exists_all_target_testing_radius
    (M : MixedAmbientCover F R)
    (hcompatible : ∀ j, RegularSingularCompatibility F (R j)) :
    ∃ η : ℝ, 0 < η ∧ η < M.width ∧ η < F.collarWidth ∧
      ∀ (j : K) (i : J ⊕ K) (x : X), x ∈ M.allTestingCenter j i →
        ∀ w ∈ closedBall (0 : ℂ) η,
          (R j).chart.symm (((R j).chart x).1, w) ∈ M.domain i := by
  obtain ⟨η, hη, hηw, hηF, hreg⟩ := M.exists_regular_target_testing_radius
  refine ⟨η, hη, hηw, hηF, ?_⟩
  intro j i x hx w hw
  cases i with
  | inl k => exact (M.singular_target_closed_tube hcompatible j k hηw hx hw).1
  | inr k => exact hreg j k x hx w hw

/-- A disc whose base actually lies in the source center also stays in the
    source extension domain; the source's own width is kept strict. -/
theorem closed_tube_mem_source (M : MixedAmbientCover F R)
    (j : K) {η : ℝ} (hη : η < M.width) {x : X}
    (hx : x ∈ M.center (Sum.inr j)) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) η) :
    (R j).chart.symm (((R j).chart x).1, w) ∈ M.domain (Sum.inr j) := by
  let P := M.shrinking.regularPatch M.width M.width_pos M.width_lt j
  have hxP : x ∈ P.center := hx
  have hz : ((P.chart x).1, w) ∈ P.box :=
    ⟨hxP.2.2.1, closedBall_subset_ball hη hw⟩
  exact P.inverse_mem_domain hz

/-- The actual source-center/target-star formulation, with membership in BOTH
    extension domains. This is the geometric testing-disc part of Condition IV,
    not the whole PreparedCover Taylor/Cauchy interface. -/
theorem exists_common_testing_on_center_star
    (M : MixedAmbientCover F R)
    (hcompatible : ∀ j, RegularSingularCompatibility F (R j)) :
    ∃ η : ℝ, 0 < η ∧ η < M.width ∧ η < F.collarWidth ∧
      ∀ (j : K) (i : J ⊕ K) (x : X),
        x ∈ M.center (Sum.inr j) ∩ M.shrinking.star i →
        ∀ w ∈ closedBall (0 : ℂ) η,
          (R j).chart.symm (((R j).chart x).1, w) ∈
            M.domain (Sum.inr j) ∩ M.domain i := by
  obtain ⟨η, hη, hηw, hηF, hmap⟩ := M.exists_all_target_testing_radius hcompatible
  refine ⟨η, hη, hηw, hηF, ?_⟩
  intro j i x hx w hw
  have hsource : x ∈ M.shrinking.center (Sum.inr j) := by
    simpa only [center, M.shrinking.actualCenter_eq] using hx.1
  have ht : x ∈ M.allTestingCenter j i := by
    cases i with
    | inl k => exact ⟨subset_closure hsource, hx.2⟩
    | inr k => exact ⟨subset_closure hsource, subset_closure hx.2⟩
  exact ⟨M.closed_tube_mem_source j hηw hx.1 hw, hmap j i x ht w hw⟩

/-- The branch-origin property is preserved in the ACTUAL shrunken regular
    patch, not only in the outer-coordinate label. -/
theorem regular_patch_compatible (M : MixedAmbientCover F R)
    (hcompatible : ∀ j, RegularSingularCompatibility F (R j)) (j : K) :
    RegularSingularCompatibility F
      (M.shrinking.regularPatch M.width M.width_pos M.width_lt j) :=
  (hcompatible j).shrink _ _ (M.shrinking.center_pos j) M.width_pos
    (M.shrinking.center_lt_outer j).le (M.width_lt j).le

end MixedAmbientCover
end
end Ueda.Extension
