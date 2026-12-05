module

public import UedaTypeLinearization.Formal.LocalSheafFrames

/-! The canonical Cartier and normal classes among actual locally free rank-one sheaves. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X J : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))

def cartierLineClass (hthin : interior P.Z = ∅) : LineClass (E := ℂ × ℂ) P.Z :=
  Cech.toLineClass _ _ (ComparisonAtlas.original P).covers_center (canonicalCartierClass P hthin)

def normalLineClass : LineClass (E := ℂ × ℂ) P.Z :=
  Cech.toLineClass _ _ (ComparisonAtlas.original P).covers_center (canonicalNormalClass P)

def HasEqualFormalLineClasses (hthin : interior P.Z = ∅) : Prop :=
  cartierLineClass P hthin = normalLineClass P

theorem lineClasses_iff_canonical (hthin : interior P.Z = ∅) :
    HasEqualFormalLineClasses P hthin ↔ HasCanonicalFormalComparison P hthin := by
  constructor
  · intro h; exact Quotient.exact h
  · intro h; exact Quotient.sound h

theorem lineClasses_iff_cartier (hthin : interior P.Z = ∅) :
    HasEqualFormalLineClasses P hthin ↔ HasFormalCartierTrivialization P hthin :=
  (lineClasses_iff_canonical P hthin).trans (canonicalComparison_iff_cartier P hthin)

theorem lineClasses_iff_comparisonClass (hthin : interior P.Z = ∅) :
    HasEqualFormalLineClasses P hthin ↔ ComparisonClassIsTrivial P hthin :=
  (lineClasses_iff_canonical P hthin).trans (comparisonClass_iff_canonical P hthin).symm

theorem lineClasses_iff_infiniteType (hthin : interior P.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve P.Z)
    (hadmissible : ∀ W, P.admissible W) (control : Main.SmallDivisorControl P.K P.D) :
    HasEqualFormalLineClasses P hthin ↔ P.InfiniteType :=
  (lineClasses_iff_canonical P hthin).trans
    (canonicalComparison_iff_infiniteType P hthin hmax hC hadmissible control)

theorem lineClasses_iff_finiteFlat (hthin : interior P.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve P.Z)
    (hadmissible : ∀ W, P.admissible W) (control : Main.SmallDivisorControl P.K P.D) :
    HasEqualFormalLineClasses P hthin ↔ Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X P.Z :=
  (lineClasses_iff_canonical P hthin).trans
    (canonicalComparison_iff_finiteFlat P hthin hmax hC hadmissible control)

end
end Ueda.Formal
