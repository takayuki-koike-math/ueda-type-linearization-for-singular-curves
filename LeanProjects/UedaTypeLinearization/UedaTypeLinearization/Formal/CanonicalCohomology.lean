module

public import UedaTypeLinearization.Formal.CohomologySheaves

/-! The manuscript's formal comparison as the zero class of an actual unit Cech quotient. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {X J : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))

def canonicalCartierCocycle (hthin : interior P.Z = ∅) :
    Cech.Cocycle (E := ℂ × ℂ) P.Z (ComparisonAtlas.original P).centerOpens :=
  ⟨(ComparisonAtlas.original P).cartierTransitions hthin,
    (ComparisonAtlas.original P).cartier_cocycle hthin⟩

def canonicalNormalCocycle :
    Cech.Cocycle (E := ℂ × ℂ) P.Z (ComparisonAtlas.original P).centerOpens :=
  ⟨(ComparisonAtlas.original P).normalTransitions, (ComparisonAtlas.original P).normal_cocycle⟩

def canonicalComparisonCocycle (hthin : interior P.Z = ∅) :
    Cech.Cocycle (E := ℂ × ℂ) P.Z (ComparisonAtlas.original P).centerOpens :=
  ⟨(ComparisonAtlas.original P).transitions hthin, (ComparisonAtlas.original P).transitions_cocycle hthin⟩

theorem canonicalComparisonCocycle_eq_div (hthin : interior P.Z = ∅) :
    canonicalComparisonCocycle P hthin = canonicalCartierCocycle P hthin / canonicalNormalCocycle P := by
  apply Subtype.ext
  funext r s
  exact (ComparisonAtlas.original P).transitions_eq_quotient hthin r s

def canonicalCartierClass (hthin : interior P.Z = ∅) :
    Cech.Class (E := ℂ × ℂ) P.Z (ComparisonAtlas.original P).centerOpens :=
  Cech.classOf _ _ (canonicalCartierCocycle P hthin)

def canonicalNormalClass : Cech.Class (E := ℂ × ℂ) P.Z (ComparisonAtlas.original P).centerOpens :=
  Cech.classOf _ _ (canonicalNormalCocycle P)

def canonicalComparisonClass (hthin : interior P.Z = ∅) :
    Cech.Class (E := ℂ × ℂ) P.Z (ComparisonAtlas.original P).centerOpens :=
  Cech.classOf _ _ (canonicalComparisonCocycle P hthin)

theorem canonicalComparisonClass_eq_div (hthin : interior P.Z = ∅) :
    canonicalComparisonClass P hthin = canonicalCartierClass P hthin / canonicalNormalClass P := by
  unfold canonicalComparisonClass canonicalCartierClass canonicalNormalClass
  rw [canonicalComparisonCocycle_eq_div, map_div]

def ComparisonClassIsTrivial (hthin : interior P.Z = ∅) : Prop := canonicalComparisonClass P hthin = 1

theorem comparisonClass_iff_canonical (hthin : interior P.Z = ∅) :
    ComparisonClassIsTrivial P hthin ↔ HasCanonicalFormalComparison P hthin := by
  unfold ComparisonClassIsTrivial
  rw [canonicalComparisonClass_eq_div, div_eq_one]
  exact Cech.class_eq_iff_sheafIso P.Z (ComparisonAtlas.original P).centerOpens
    (canonicalCartierCocycle P hthin) (canonicalNormalCocycle P)

theorem comparisonClass_iff_cartier (hthin : interior P.Z = ∅) :
    ComparisonClassIsTrivial P hthin ↔ HasFormalCartierTrivialization P hthin :=
  (comparisonClass_iff_canonical P hthin).trans (canonicalComparison_iff_cartier P hthin)

theorem comparisonClass_iff_infiniteType (hthin : interior P.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve P.Z)
    (hadmissible : ∀ W, P.admissible W) (control : Main.SmallDivisorControl P.K P.D) :
    ComparisonClassIsTrivial P hthin ↔ P.InfiniteType :=
  (comparisonClass_iff_canonical P hthin).trans
    (canonicalComparison_iff_infiniteType P hthin hmax hC hadmissible control)

theorem comparisonClass_iff_finiteFlat (hthin : interior P.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve P.Z)
    (hadmissible : ∀ W, P.admissible W) (control : Main.SmallDivisorControl P.K P.D) :
    ComparisonClassIsTrivial P hthin ↔ Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X P.Z :=
  (comparisonClass_iff_canonical P hthin).trans
    (canonicalComparison_iff_finiteFlat P hthin hmax hC hadmissible control)

end
end Ueda.Formal
