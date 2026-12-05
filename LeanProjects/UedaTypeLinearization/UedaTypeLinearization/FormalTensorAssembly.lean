module

public import UedaTypeLinearization.Formal.TensorUniversal

/-! Formal Cartier comparison is the tensor product with the inverse flat normal model. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option Elab.async false

namespace Cech
variable {E X R : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  (C : Set X) (W : R → Opens C) (hc : ∀ p : C, ∃ r, p ∈ W r)
  (a b : Cocycle (E := E) C W)

include hc in
theorem tensorTrivial_iff_product_class :
    Nonempty (SheafOfModules.unit (sectionRingSheaf (E := E) C) ≅
      Descent.moduleSheaf C W (a * b).val) ↔ classOf C W a * classOf C W b = 1 := by
  rw [← map_mul]
  exact (class_eq_one_iff_sheafTrivial C W hc (a * b)).symm

include hc in
theorem inverse_tensor_trivial :
    Nonempty (SheafOfModules.unit (sectionRingSheaf (E := E) C) ≅
      Descent.moduleSheaf C W (a * a⁻¹).val) := by
  apply (tensorTrivial_iff_product_class C W hc a a⁻¹).mpr
  rw [map_inv, mul_inv_cancel]

include hc in
theorem tensorCancellation_iff_class_eq :
    Nonempty (SheafOfModules.unit (sectionRingSheaf (E := E) C) ≅
      Descent.moduleSheaf C W (a * b⁻¹).val) ↔ classOf C W a = classOf C W b := by
  rw [tensorTrivial_iff_product_class C W hc, map_inv, ← div_eq_mul_inv, div_eq_one]

end Cech

variable {X J : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1)) (hthin : interior P.Z = ∅)

def comparisonTensorSheaf : SheafOfModules.{0} (sectionRingSheaf (E := ℂ × ℂ) P.Z) :=
  Descent.moduleSheaf P.Z (ComparisonAtlas.original P).centerOpens
    (canonicalCartierCocycle P hthin * (canonicalNormalCocycle P)⁻¹).val

def comparisonTensorPairing :
    SheafBilinear P.Z (canonicalCartierSheaf P hthin)
      (Descent.moduleSheaf P.Z (ComparisonAtlas.original P).centerOpens
        ((canonicalNormalCocycle P)⁻¹).val) (comparisonTensorSheaf P hthin) :=
  Descent.multiplication P.Z (ComparisonAtlas.original P).centerOpens
    (canonicalCartierCocycle P hthin) (canonicalNormalCocycle P)⁻¹

theorem comparisonTensor_isTensor : IsTensorPairing P.Z (comparisonTensorPairing P hthin) :=
  Descent.multiplication_isTensor P.Z (ComparisonAtlas.original P).centerOpens
    (canonicalCartierCocycle P hthin) (canonicalNormalCocycle P)⁻¹
    (ComparisonAtlas.original P).covers_center

theorem tensorComparison_iff_cartier :
    Nonempty (SheafOfModules.unit (sectionRingSheaf (E := ℂ × ℂ) P.Z) ≅
      comparisonTensorSheaf P hthin) ↔ HasFormalCartierTrivialization P hthin := by
  apply (Cech.tensorCancellation_iff_class_eq P.Z (ComparisonAtlas.original P).centerOpens
    (ComparisonAtlas.original P).covers_center (canonicalCartierCocycle P hthin)
    (canonicalNormalCocycle P)).trans
  exact (Cech.class_eq_iff_sheafIso P.Z (ComparisonAtlas.original P).centerOpens
    (canonicalCartierCocycle P hthin) (canonicalNormalCocycle P)).trans
      (canonicalComparison_iff_cartier P hthin)

theorem tensorComparison_iff_infiniteType
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve P.Z)
    (hadmissible : ∀ W, P.admissible W) (control : Main.SmallDivisorControl P.K P.D) :
    Nonempty (SheafOfModules.unit (sectionRingSheaf (E := ℂ × ℂ) P.Z) ≅
      comparisonTensorSheaf P hthin) ↔ P.InfiniteType :=
  (tensorComparison_iff_cartier P hthin).trans
    (cartierTrivialization_iff_infiniteType P hthin hmax hC hadmissible control)

end
end Ueda.Formal
