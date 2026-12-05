module

public import UedaTypeLinearization.Formal.PicardTensorClasses

/-! The formal comparison condition is the identity element of the tensor Picard group. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option Elab.async false
variable {X J : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1)) (hthin : interior P.Z = ∅)

def comparisonPicardClass : LineClass.{0} (E := ℂ × ℂ) P.Z :=
  cartierLineClass P hthin / normalLineClass P

def PicardComparisonIsTrivial : Prop := comparisonPicardClass P hthin = 1

theorem comparisonPicardClass_from_cech :
    Cech.toPicardHom P.Z (ComparisonAtlas.original P).centerOpens
      (ComparisonAtlas.original P).covers_center (canonicalComparisonClass P hthin) =
      comparisonPicardClass P hthin := by
  rw [canonicalComparisonClass_eq_div, map_div]
  exact congrArg₂ (· / ·)
    (Cech.toPicardHom_apply P.Z _ (ComparisonAtlas.original P).covers_center (canonicalCartierClass P hthin))
    (Cech.toPicardHom_apply P.Z _ (ComparisonAtlas.original P).covers_center (canonicalNormalClass P))

theorem picardComparison_iff_lineClasses :
    PicardComparisonIsTrivial P hthin ↔ HasEqualFormalLineClasses P hthin := div_eq_one

theorem picardComparison_iff_cartier :
    PicardComparisonIsTrivial P hthin ↔ HasFormalCartierTrivialization P hthin :=
  (picardComparison_iff_lineClasses P hthin).trans (lineClasses_iff_cartier P hthin)

theorem picardComparison_iff_tensorTrivial :
    PicardComparisonIsTrivial P hthin ↔
      Nonempty (SheafOfModules.unit (sectionRingSheaf (E := ℂ × ℂ) P.Z) ≅
        comparisonTensorSheaf P hthin) :=
  (picardComparison_iff_cartier P hthin).trans (tensorComparison_iff_cartier P hthin).symm

theorem picardComparison_iff_infiniteType
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve P.Z)
    (hadmissible : ∀ W, P.admissible W) (control : Main.SmallDivisorControl P.K P.D) :
    PicardComparisonIsTrivial P hthin ↔ P.InfiniteType :=
  (picardComparison_iff_lineClasses P hthin).trans
    (lineClasses_iff_infiniteType P hthin hmax hC hadmissible control)

theorem picardComparison_iff_finiteFlat
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve P.Z)
    (hadmissible : ∀ W, P.admissible W) (control : Main.SmallDivisorControl P.K P.D) :
    PicardComparisonIsTrivial P hthin ↔ Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X P.Z :=
  (picardComparison_iff_lineClasses P hthin).trans
    (lineClasses_iff_finiteFlat P hthin hmax hC hadmissible control)

end
end Ueda.Formal
