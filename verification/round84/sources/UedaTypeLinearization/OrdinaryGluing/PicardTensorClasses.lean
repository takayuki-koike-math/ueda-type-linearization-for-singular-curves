module

public import UedaTypeLinearization.OrdinaryGluing.GlobalPicardGroup
public import UedaTypeLinearization.OrdinaryGluing.TensorUniversal


/-! The classified line sheaves carry the actual tensor-product Picard group law. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.OrdinaryGluing
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1000000
set_option Elab.async false
variable {X : Type}
  [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  (C : Set X)

instance lineClassCommGroup : CommGroup (LineClass C) :=
  (Cech.globalClassification C).symm.commGroup

def picardClassification : Cech.GlobalClass C ≃* LineClass C :=
  ((Cech.globalClassification C).symm.mulEquiv).symm

namespace Cech
variable {R : Type} (W : R → Opens C) (hc : ∀ p : C, ∃ r, p ∈ W r)

theorem classification_globalOfClass (x : Class C W) :
    globalClassification C (globalOfClass C W hc x) = toLineClass C W hc x := by
  refine Quotient.inductionOn x ?_
  intro a
  rfl

def toPicardHom : Class C W →* LineClass C :=
  (picardClassification C).toMonoidHom.comp (globalClassHom C W hc)

theorem toPicardHom_apply (x : Class C W) : toPicardHom C W hc x = toLineClass C W hc x :=
  classification_globalOfClass C W hc x

theorem toLineClass_mul (x y : Class C W) :
    toLineClass C W hc (x * y) = toLineClass C W hc x * toLineClass C W hc y :=
  (toPicardHom_apply C W hc (x * y)).symm.trans
    ((map_mul (toPicardHom C W hc) x y).trans
      (congrArg₂ (· * ·) (toPicardHom_apply C W hc x) (toPicardHom_apply C W hc y)))

theorem toLineClass_one : toLineClass C W hc 1 = 1 :=
  (toPicardHom_apply C W hc 1).symm.trans (map_one (toPicardHom C W hc))

theorem toLineClass_inv (x : Class C W) :
    toLineClass C W hc x⁻¹ = (toLineClass C W hc x)⁻¹ :=
  (toPicardHom_apply C W hc x⁻¹).symm.trans
    ((map_inv (toPicardHom C W hc) x).trans (congrArg Inv.inv (toPicardHom_apply C W hc x)))

theorem toPicardHom_injective : Function.Injective (toPicardHom C W hc) := by
  intro x y h
  apply toLineClass_injective C W hc
  exact (toPicardHom_apply C W hc x).symm.trans (h.trans (toPicardHom_apply C W hc y))

end Cech

abbrev TensorRepresents := Ordinary.TensorRepresents C

theorem lineClass_mul_tensor (x y : LineClass C) : TensorRepresents C x y (x * y) := by
  obtain ⟨R, W, hc, q, hq⟩ := every_lineClass_has_cech_representative x
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (Cech.coboundaries C W) q
  have hx : Cech.toLineClass C W hc (Cech.classOf C W a) = x :=
    (congrArg (Cech.toLineClass C W hc) ha).trans hq
  obtain ⟨S, V, hd, z, hz⟩ := every_lineClass_has_cech_representative y
  obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective (Cech.coboundaries C V) z
  have hy : Cech.toLineClass C V hd (Cech.classOf C V b) = y :=
    (congrArg (Cech.toLineClass C V hd) hb).trans hz
  let A : Cech.Presentation C := ⟨R, W, hc, a⟩
  let B : Cech.Presentation C := ⟨S, V, hd, b⟩
  let F := A.leftRefinement B
  let G := A.rightRefinement B
  let aa := F.pullCocycle a
  let bb := G.pullCocycle b
  have hxa : Cech.toLineClass C (A.commonOpen B) (A.commonCover B)
      (Cech.classOf C (A.commonOpen B) aa) = x :=
    (Cech.toLineClass_refinement C W hc F (Cech.classOf C W a)).trans hx
  have hyb : Cech.toLineClass C (A.commonOpen B) (A.commonCover B)
      (Cech.classOf C (A.commonOpen B) bb) = y :=
    (Cech.toLineClass_refinement C V hd G (Cech.classOf C V b)).trans hy
  refine ⟨Cech.lineSheaf C _ (A.commonCover B) aa, Cech.lineSheaf C _ (A.commonCover B) bb,
    Cech.lineSheaf C _ (A.commonCover B) (aa * bb), hxa, hyb, ?_,
    Descent.multiplication C _ aa bb, Descent.multiplication_isTensor C _ aa bb (A.commonCover B)⟩
  change Cech.toLineClass C _ (A.commonCover B) (Cech.classOf C _ (aa * bb)) = x * y
  rw [map_mul, Cech.toLineClass_mul, hxa, hyb]

theorem lineClass_inverse_tensor (x : LineClass C) : TensorRepresents C x x⁻¹ 1 := by
  simpa only [mul_inv_cancel] using lineClass_mul_tensor C x x⁻¹

end
end Ueda.OrdinaryGluing
