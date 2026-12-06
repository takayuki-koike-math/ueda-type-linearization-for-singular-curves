module
public import UedaTypeLinearization.Background.CoherentIdealStalkGeneration

/-! Oka II itself implies the finite-generation interface used by the
previous release. The analytic set, its vanishing functions, and its germ
ideal are the existing objects, with no change to the curve definition. -/
@[expose] public section
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace Ueda.Background
open AnalyticSheaf
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem okaSecondIdealFiniteGeneration_of_coherence (hOka : OkaSecondCoherence) :
    OkaSecondIdealFiniteGeneration X := by
  intro C hC ha p hp
  let D : Opens X := ⊤
  let Z : Set D := Subtype.val ⁻¹' C
  have hZ : IsClosed Z := hC.preimage continuous_subtype_val
  have hA : LocallyAnalytic (E := ℂ × ℂ) D Z := by
    intro q hq
    obtain ⟨V, hV, hqV, n, f, hf, he⟩ := ha q.val hq
    exact ⟨V, hV, hqV, subset_univ _, n, f, hf, fun z hz => he z.val hz⟩
  haveI : (idealSheaf (E := ℂ × ℂ) D Z).IsFiniteType := (hOka X D Z hZ hA).1
  have hZC : ambientSubset D Z = C := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩; exact hq
    · intro hx; exact ⟨⟨x, mem_univ _⟩, hx, rfl⟩
  simpa only [hZC] using ideal_finiteType_function_generators D Z ⟨p, mem_univ _⟩

end
end Ueda.Background
