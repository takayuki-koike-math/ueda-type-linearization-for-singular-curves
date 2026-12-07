module
public import UedaTypeLinearization.Normalization.BranchZeroSet
public import UedaTypeLinearization.Normalization.SurfaceDiscResolution

/-! Distinct local branches and their actual holomorphic equations on the
original complex surface. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology Manifold ContDiff BigOperators
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Extension
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
namespace SurfaceModel
variable {C : Set X} {p : X} (S : SurfaceModel C p)

def branchDisc (b : S.model.BranchImage) (t : ℂ) : X :=
  (centeredSurfaceChart p).symm ((S.model.distinctBranch b).parametrization t)

theorem branchDisc_zero (b : S.model.BranchImage) : S.branchDisc b 0 = p := by
  rw [branchDisc, (S.model.distinctBranch b).parametrization_zero, centeredSurfaceChart_inverse_zero]

theorem branchDisc_holomorphic (b : S.model.BranchImage) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (S.branchDisc b) (ball 0 1) :=
  S.disc_holomorphic (Classical.choose b.property)

theorem branchDisc_mem (b : S.model.BranchImage) (t : ℂ) (ht : t ∈ ball 0 1) :
    S.branchDisc b t ∈ C ∩ S.domain := S.disc_mem (Classical.choose b.property) t ht

theorem branchDisc_injective (b : S.model.BranchImage) : Set.InjOn (S.branchDisc b) (ball 0 1) :=
  S.disc_injective (Classical.choose b.property)

def separatedMap : S.model.SeparatedDiscSource → ↥(C ∩ S.domain) :=
  S.fromRoot ∘ S.model.separatedDiscMap

theorem separatedMap_proper : IsProperMap S.separatedMap :=
  S.rootHomeomorph.isProperMap.comp S.model.proper_separatedDiscMap

theorem separatedMap_surjective : Function.Surjective S.separatedMap :=
  S.rootHomeomorph.surjective.comp S.model.separatedDiscMap_surjective

theorem separatedMap_finite_fibres (q : ↥(C ∩ S.domain)) : (S.separatedMap ⁻¹' {q}).Finite := by
  apply (S.model.finite_separatedDiscMap_fibre (S.toRoot q)).subset
  intro z hz
  have he : S.fromRoot (S.model.separatedDiscMap z) = q := hz
  rw [← S.fromRoot_toRoot q] at he
  exact S.rootHomeomorph.injective he

theorem branchDiscs_cover (q : ↥(C ∩ S.domain)) :
    ∃ (b : S.model.BranchImage) (t : ℂ), t ∈ ball 0 1 ∧ S.branchDisc b t = q.val := by
  obtain ⟨⟨b,t⟩, he⟩ := S.separatedMap_surjective q
  exact ⟨b, t.val, t.property, congrArg Subtype.val he⟩

def branchEquation (b : S.model.BranchImage) (q : X) : ℂ :=
  (S.model.distinctBranch b).branchEquation (S.chart q)

theorem chart_holomorphic : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ S.chart S.chart.source := by
  exact S.model.preparation.coordinateChange.symm.contDiff.contMDiff.comp_contMDiffOn
    ((contMDiffOn_centeredSurfaceChart p).mono (fun _ h => h.1))

theorem branchEquation_holomorphic (b : S.model.BranchImage) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (S.branchEquation b) S.domain := by
  let U := {z : ℂ × ℂ | z.1 ∈ ball 0 S.model.radius}
  have hU : IsOpen U := isOpen_ball.preimage continuous_fst
  exact ((S.model.distinctBranch b).branchEquation_analytic.contDiffOn hU.uniqueDiffOn).contMDiffOn.comp
    (S.chart_holomorphic.mono inter_subset_left) (fun _ h => h.2.1)

theorem branchEquation_zero (b : S.model.BranchImage) : S.branchEquation b p = 0 := by
  rw [branchEquation, S.chart_center, (S.model.distinctBranch b).branchEquation_zero]

theorem branchEquation_zero_iff (b : S.model.BranchImage) (q : ↥(C ∩ S.domain)) :
    S.branchEquation b q.val = 0 ↔ S.toRoot q ∈ b.val := by
  rw [← S.model.distinctBranch_range b]
  exact (S.model.distinctBranch b).branchEquation_root_iff_all (S.toRoot q)

theorem branchEquation_on_disc (b : S.model.BranchImage) (t : ℂ) (ht : t ∈ ball 0 1) :
    S.branchEquation b (S.branchDisc b t) = 0 := by
  let q : ↥(C ∩ S.domain) := S.fromRoot ((S.model.distinctBranch b).rootMap ⟨t,ht⟩)
  apply (S.branchEquation_zero_iff b q).mpr
  rw [S.toRoot_fromRoot, ← S.model.distinctBranch_range b]
  exact ⟨⟨t,ht⟩, rfl⟩

theorem branchEquation_product_zero (q : X) (hq : q ∈ C ∩ S.domain) :
    (∏ b : S.model.BranchImage, S.branchEquation b q) = 0 := by
  obtain ⟨b, hb⟩ := S.model.distinctBranch_cover (S.toRoot ⟨q,hq⟩)
  exact Finset.prod_eq_zero_iff.mpr ⟨b, Finset.mem_univ _, (S.branchEquation_zero_iff b ⟨q,hq⟩).mpr hb⟩

end SurfaceModel
end
end Ueda.Normalization
