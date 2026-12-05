module
public import UedaTypeLinearization.Formal.GeneralLineClassification

/-! General formal line-sheaf classification, alongside the manuscript's analytic endpoints. -/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X J : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))

theorem canonical_models_locallyRankOne (hthin : interior P.Z = ∅) :
    LocallyRankOne P.Z (canonicalCartierSheaf P hthin) ∧
      LocallyRankOne P.Z (canonicalNormalSheaf P) :=
  ⟨(Cech.lineSheaf _ _ (ComparisonAtlas.original P).covers_center
      (canonicalCartierCocycle P hthin)).property,
    (Cech.lineSheaf _ _ (ComparisonAtlas.original P).covers_center
      (canonicalNormalCocycle P)).property⟩

end
end Ueda.Formal
