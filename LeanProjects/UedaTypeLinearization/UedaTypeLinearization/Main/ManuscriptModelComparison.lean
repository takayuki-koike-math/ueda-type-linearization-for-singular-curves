module

public import UedaTypeLinearization.ManuscriptFormalAssembly

/-! The normal extension used by the constructed analytic model is an
extension of the manuscript's ordinary normal bundle. -/

@[expose] public section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  (B : ClassicalCoverFacts X) {C : Set X} (hC : ReducedAnalyticCurve C)
  {Λ : Type} (V : Λ → Set X) (hV : ∀ a, IsOpen (V a))
  (T : Conormal.UnitarySheafPresentation C V hV (Conormal.normalModuleSheaf (E := ℂ × ℂ) C))

def recoveredCenterFraming :=
  let e := Iso.refl (Conormal.normalModuleSheaf (E := ℂ × ℂ) C)
  let D0 := fun p : C => (B.cartier C hC p).some.toPrincipal
  let hd := Conormal.classical_biduality C hC B.cartier B.reduced
  (T.recoveredPresentation e hd D0).centerFraming (Iso.refl _) D0

theorem constructed_normal_extension_class
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    {R : Type} (H : Flat.NeighborhoodCocycleExtension C V (recoveredCenterFraming B hC V hV T).transition R) :
    H.normalModel.centerClass Pic = Ordinary.manuscriptNormalClass A0 := by
  have h := H.normalModel_centerClass Pic hV T.covers
  have hn : Flat.classOf _ ((recoveredCenterFraming B hC V hV T).transition⁻¹) =
      Flat.classOf _ T.transition := T.recovered_normal_class (Iso.refl _)
        (Conormal.classical_biduality C hC B.cartier B.reduced)
        (fun p : C => (B.cartier C hC p).some.toPrincipal)
  rw [hn] at h
  exact h.trans ((Pic.flat_represents Λ V hV _ T).trans (Ordinary.manuscriptNormalClass_eq A0).symm)

theorem constructed_extension_matches_arbitrary
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hmax : Background.CompactReducedNormRigidity X) (hc : IsCompact C)
    {R : Type} (H : Flat.NeighborhoodCocycleExtension C V (recoveredCenterFraming B hC V hV T).transition R)
    (L : Ordinary.ExtensionOf Pic (Ordinary.manuscriptNormalClass A0)) :
    H.normalModel.formalClass = L.val.formalClass :=
  H.normalModel.formalClass_eq L.val Pic hmax hC hc
    ((constructed_normal_extension_class B hC V hV T Pic N A0 H).trans L.property.symm)

end
end Ueda.Geometry
