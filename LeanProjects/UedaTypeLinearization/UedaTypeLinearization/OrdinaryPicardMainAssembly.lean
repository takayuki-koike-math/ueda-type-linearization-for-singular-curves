module

public import UedaTypeLinearization.Ordinary.OrdinaryOrderEntry
public import UedaTypeLinearization.Ordinary.OrdinaryDiophantineEntry

/-! Completed ordinary-normal/Picard entry bridges for both quantitative
models, with exact torsion order and the standard Euclidean condition. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Ordinary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] {C : Set X}

def classicalPicardTheory (hPic : Background.OrdinaryLineBundleClassification X)
    (hC : Geometry.ReducedAnalyticCurve C) : PicardTheory C := (hPic C hC).some

theorem unitary_order_eq_picard (P : PicardTheory C) (L : P.UnitaryClass) :
    letI := P.group; orderOf L = orderOf L.val := by
  letI := P.group
  exact (Subgroup.orderOf_coe L).symm

theorem unitary_torsion_iff_picard (P : PicardTheory C) (L : P.UnitaryClass) :
    letI := P.group; IsOfFinOrder L ↔ IsOfFinOrder L.val := by
  letI := P.group
  exact (show Function.Injective P.unitary.subtype from Subtype.coe_injective).isOfFinOrder_iff.symm

theorem formal_picard_model_choice_independent {J K : Type} [Fintype J] [Fintype K]
    (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))
    (Q : Main.PreparedCover (ℂ × ℂ) X K (Fin 1)) (hcenter : P.Z = Q.Z)
    (hp : interior P.Z = ∅) (hq : interior Q.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve P.Z)
    (hpa : ∀ W, P.admissible W) (hqa : ∀ W, Q.admissible W)
    (cp : Main.SmallDivisorControl P.K P.D) (cq : Main.SmallDivisorControl Q.K Q.D) :
    Formal.PicardComparisonIsTrivial P hp ↔ Formal.PicardComparisonIsTrivial Q hq :=
  (Formal.picardComparison_iff_cartier P hp).trans
    ((Formal.cartierTrivialization_choice_independent P Q hcenter hp hq hmax hC hpa hqa cp cq).trans
      (Formal.picardComparison_iff_cartier Q hq).symm)

end
end Ueda.Ordinary
