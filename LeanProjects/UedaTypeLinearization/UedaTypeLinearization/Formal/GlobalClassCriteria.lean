module
public import UedaTypeLinearization.Formal.GlobalCechClassification

/-! Canonical Cartier and normal comparison in the covering-independent Cech classification. -/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X J : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))

def cartierPresentation (hthin : interior P.Z = ∅) : Cech.Presentation (E := ℂ × ℂ) P.Z where
  Index := J
  opens := (ComparisonAtlas.original P).centerOpens
  covers := (ComparisonAtlas.original P).covers_center
  cocycle := canonicalCartierCocycle P hthin

def normalPresentation : Cech.Presentation (E := ℂ × ℂ) P.Z where
  Index := J
  opens := (ComparisonAtlas.original P).centerOpens
  covers := (ComparisonAtlas.original P).covers_center
  cocycle := canonicalNormalCocycle P

def HasEqualGlobalCechClasses (hthin : interior P.Z = ∅) : Prop :=
  (Quotient.mk (Cech.presentationSetoid (E := ℂ × ℂ) P.Z) (cartierPresentation P hthin) :
    Cech.GlobalClass (E := ℂ × ℂ) P.Z) = Quotient.mk _ (normalPresentation P)

theorem globalCech_iff_lineClasses (hthin : interior P.Z = ∅) :
    HasEqualGlobalCechClasses P hthin ↔ HasEqualFormalLineClasses P hthin := by
  constructor
  · intro h; exact congrArg (Cech.globalToLineClass P.Z) h
  · intro h; exact Cech.globalToLineClass_injective P.Z h

theorem globalCech_iff_cartier (hthin : interior P.Z = ∅) :
    HasEqualGlobalCechClasses P hthin ↔ HasFormalCartierTrivialization P hthin :=
  (globalCech_iff_lineClasses P hthin).trans (lineClasses_iff_cartier P hthin)

theorem globalCech_iff_infiniteType (hthin : interior P.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve P.Z)
    (hadmissible : ∀ W, P.admissible W) (control : Main.SmallDivisorControl P.K P.D) :
    HasEqualGlobalCechClasses P hthin ↔ P.InfiniteType :=
  (globalCech_iff_lineClasses P hthin).trans
    (lineClasses_iff_infiniteType P hthin hmax hC hadmissible control)

theorem globalCech_iff_finiteFlat (hthin : interior P.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve P.Z)
    (hadmissible : ∀ W, P.admissible W) (control : Main.SmallDivisorControl P.K P.D) :
    HasEqualGlobalCechClasses P hthin ↔ Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X P.Z :=
  (globalCech_iff_lineClasses P hthin).trans
    (lineClasses_iff_finiteFlat P hthin hmax hC hadmissible control)

end
end Ueda.Formal
