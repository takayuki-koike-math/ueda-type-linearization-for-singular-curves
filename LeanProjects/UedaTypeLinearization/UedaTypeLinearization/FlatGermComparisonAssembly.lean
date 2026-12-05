module

public import UedaTypeLinearization.Ordinary.FlatGermComparison

/-! Existence and choice independence of arbitrary unitary flat extensions.
Formal independence uses only compact Picard injectivity; actual ambient
comparison additionally uses explicit classical cochain continuity. -/

@[expose] public section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Ordinary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] {C : Set X}

def ExtensionOf (P : PicardTheory C) (L : PicardClass C) :=
  {A : Flat.NeighborhoodPresentation C // A.centerClass P = L}

theorem exists_unitary_extension (P : PicardTheory C)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (L : LineSheaf C) (hflat : classOf C L ∈ P.unitary) :
    Nonempty (ExtensionOf P (classOf C L)) := by
  obtain ⟨J, V, hV, ⟨T⟩⟩ := P.exists_presentation_on_line L hflat
  obtain ⟨R, hR, ⟨H⟩⟩ := hExtension C hC hcompact J V hV T.covers T.transition
  let A : Flat.NeighborhoodPresentation C := ⟨R, H.domain, H.isOpen, H.covers, H.transition⟩
  have he := P.flat_refinement V hV T.covers H.domain H.isOpen H.covers
    H.source H.subordinate T.transition
  change P.flat R H.domain H.isOpen H.covers
    (Flat.classOf _ (H.centerRefinement.pull _ _ T.transition)) = _ at he
  rw [H.pull_cocycle] at he
  exact ⟨⟨A, he.trans (P.flat_represents J V hV L.val T)⟩⟩

theorem extension_formal_class_independent (P : PicardTheory C) (L : PicardClass C)
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve C)
    (hcompact : IsCompact C) (A B : ExtensionOf P L) : A.val.formalClass = B.val.formalClass :=
  A.val.formalClass_eq B.val P hmax hC hcompact (A.property.trans B.property.symm)

theorem extension_germ_independent (P : PicardTheory C) (L : PicardClass C)
    (hcontinuity : Background.CompactUnitaryCochainContinuity X)
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve C)
    (hcompact : IsCompact C) (A B : ExtensionOf P L) : Nonempty (Flat.GermIso A.val B.val) :=
  A.val.exists_germIso B.val hcontinuity P hmax hC hcompact (A.property.trans B.property.symm)

end
end Ueda.Ordinary
