module

public import UedaTypeLinearization.Formal.RefinementSheaf

/-! Formal comparison on the original prepared cover, independent of all refinements. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {X J R : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))

namespace ComparisonAtlas

def original : ComparisonAtlas P J where
  domain := P.V
  isOpen := P.hV
  source := id
  subordinate _ := Set.Subset.rfl
  covers := P.hZcover

variable {P} (A : ComparisonAtlas P R)

def refinesOriginal : Descent.Refinement P.Z (original P).centerOpens A.centerOpens where
  source := A.source
  subordinate r _ h := A.subordinate r h
  covers := A.covers_center

theorem refined_cartierTransitions (hthin : interior P.Z = ∅) :
    A.refinesOriginal.transition ((original P).cartierTransitions hthin) = A.cartierTransitions hthin := by
  funext r s
  apply Units.ext
  apply Subtype.ext
  funext n
  apply Subtype.ext
  funext p
  rfl

theorem refined_normalTransitions :
    A.refinesOriginal.transition (original P).normalTransitions = A.normalTransitions := by
  funext r s
  apply Units.ext
  apply Subtype.ext
  funext n
  apply Subtype.ext
  funext p
  rfl

theorem refined_comparisonTransitions (hthin : interior P.Z = ∅) :
    A.refinesOriginal.transition ((original P).transitions hthin) = A.transitions hthin := by
  funext r s
  apply Units.ext
  apply Subtype.ext
  funext n
  apply Subtype.ext
  funext p
  rfl

def cartierRefinementIso (hthin : interior P.Z = ∅) :
    (original P).cartierSheaf hthin ≅ A.cartierSheaf hthin := by
  change Descent.moduleSheaf _ _ _ ≅ Descent.moduleSheaf _ _ _
  rw [← A.refined_cartierTransitions hthin]
  exact A.refinesOriginal.sheafIso _ ((original P).cartier_cocycle hthin)

def normalRefinementIso : (original P).normalSheaf ≅ A.normalSheaf := by
  change Descent.moduleSheaf _ _ _ ≅ Descent.moduleSheaf _ _ _
  rw [← A.refined_normalTransitions]
  exact A.refinesOriginal.sheafIso _ (original P).normal_cocycle

def comparisonRefinementIso (hthin : interior P.Z = ∅) :
    (original P).sheaf hthin ≅ A.sheaf hthin := by
  change Descent.moduleSheaf _ _ _ ≅ Descent.moduleSheaf _ _ _
  rw [← A.refined_comparisonTransitions hthin]
  exact A.refinesOriginal.sheafIso _ ((original P).transitions_cocycle hthin)

end ComparisonAtlas

def canonicalCartierSheaf (hthin : interior P.Z = ∅) :
    SheafOfModules (sectionRingSheaf (E := ℂ × ℂ) P.Z) :=
  (ComparisonAtlas.original P).cartierSheaf hthin

def canonicalNormalSheaf : SheafOfModules (sectionRingSheaf (E := ℂ × ℂ) P.Z) :=
  (ComparisonAtlas.original P).normalSheaf

def HasCanonicalFormalComparison (hthin : interior P.Z = ∅) : Prop :=
  Nonempty (canonicalCartierSheaf P hthin ≅ canonicalNormalSheaf P)

theorem canonicalComparison_iff_atlasIso (hthin : interior P.Z = ∅) (A : ComparisonAtlas P R) :
    HasCanonicalFormalComparison P hthin ↔ A.HasCartierNormalIso hthin := by
  constructor
  · rintro ⟨e⟩
    exact ⟨(A.cartierRefinementIso hthin).symm ≪≫ e ≪≫ A.normalRefinementIso⟩
  · rintro ⟨e⟩
    exact ⟨A.cartierRefinementIso hthin ≪≫ e ≪≫ A.normalRefinementIso.symm⟩

theorem canonicalComparison_iff_cartierNormal (hthin : interior P.Z = ∅) :
    HasCanonicalFormalComparison P hthin ↔ HasFormalCartierNormalIso P hthin := by
  constructor
  · intro h
    exact ⟨J, ComparisonAtlas.original P, h⟩
  · rintro ⟨R, A, h⟩
    exact (canonicalComparison_iff_atlasIso P hthin A).mpr h

theorem canonicalComparison_iff_cartier (hthin : interior P.Z = ∅) :
    HasCanonicalFormalComparison P hthin ↔ HasFormalCartierTrivialization P hthin :=
  (canonicalComparison_iff_cartierNormal P hthin).trans (cartierNormalIso_iff_cartier P hthin)

theorem canonicalComparison_iff_infiniteType (hthin : interior P.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve P.Z)
    (hadmissible : ∀ W, P.admissible W) (control : Main.SmallDivisorControl P.K P.D) :
    HasCanonicalFormalComparison P hthin ↔ P.InfiniteType :=
  (canonicalComparison_iff_cartierNormal P hthin).trans
    (cartierNormalIso_iff_infiniteType P hthin hmax hC hadmissible control)

theorem canonicalComparison_iff_finiteFlat (hthin : interior P.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve P.Z)
    (hadmissible : ∀ W, P.admissible W) (control : Main.SmallDivisorControl P.K P.D) :
    HasCanonicalFormalComparison P hthin ↔ Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X P.Z :=
  (canonicalComparison_iff_cartierNormal P hthin).trans
    (cartierNormalIso_iff_finiteFlat P hthin hmax hC hadmissible control)

end
end Ueda.Formal
