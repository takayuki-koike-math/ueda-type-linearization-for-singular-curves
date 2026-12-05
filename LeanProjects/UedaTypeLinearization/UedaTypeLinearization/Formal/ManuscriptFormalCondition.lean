module

public import UedaTypeLinearization.Formal.PreparedFlatFormalClass

/-! The manuscript's infinite-type condition: the actual formal Picard
class of O_X(C) divided by an arbitrary flat normal extension is trivial.
No prepared cover is part of this definition. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

def classicalDefiningCover (C : Set X) (hC : ReducedAnalyticCurve C)
    (hCartier : Background.ReducedCurveLocalEquations X) :
    Main.ScalarDefiningCover (ℂ × ℂ) X C C Set.univ where
  ambient_isOpen := isOpen_univ
  domain p := (classicalEquationFamily C hC hCartier p).domain
  isOpen p := (classicalEquationFamily C hC hCartier p).isOpen
  subordinate _ _ _ := mem_univ _
  covers p hp := mem_iUnion.mpr ⟨⟨p, hp⟩, (classicalEquationFamily C hC hCartier ⟨p, hp⟩).point_mem⟩
  coord p := (classicalEquationFamily C hC hCartier p).func
  holomorphic p := (classicalEquationFamily C hC hCartier p).holomorphic
  zero_iff p := (classicalEquationFamily C hC hCartier p).zero_iff
  generates p := (classicalEquationFamily C hC hCartier p).generates

end
end Ueda.Geometry

namespace Ueda.Manuscript
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  (C : Set X) (hC : Geometry.ReducedAnalyticCurve C)
  (hCartier : Background.ReducedCurveLocalEquations X)
  (hReduced : Background.ReducedCurveGeneratorsReduced X)

def divisorClass : Formal.LineClass.{0} (E := ℂ × ℂ) C :=
  (Geometry.classicalDefiningCover C hC hCartier).cartierClass
    (Geometry.reduced_curve_empty_interior C hC hCartier hReduced)

def comparisonClass (L : Flat.NeighborhoodPresentation C) : Formal.LineClass.{0} (E := ℂ × ℂ) C :=
  divisorClass C hC hCartier hReduced / L.formalClass

/-- Triviality of [C] tensor the inverse arbitrary flat normal extension
on the genuine formal completion. It is not defined via linearizability. -/
def InfiniteType (L : Flat.NeighborhoodPresentation C) : Prop :=
  comparisonClass C hC hCartier hReduced L = 1

theorem divisorClass_from_any_atlas {J : Type} {Ω : Set X}
    (D : Main.ScalarDefiningCover (ℂ × ℂ) X J C Ω) (hp : interior C = ∅) :
    divisorClass C hC hCartier hReduced = D.cartierClass hp :=
  (Geometry.classicalDefiningCover C hC hCartier).cartierClass_independent D hp

theorem infiniteType_iff_any_atlas {J : Type} {Ω : Set X}
    (D : Main.ScalarDefiningCover (ℂ × ℂ) X J C Ω) (hp : interior C = ∅)
    (L : Flat.NeighborhoodPresentation C) :
    InfiniteType C hC hCartier hReduced L ↔ D.cartierClass hp = L.formalClass := by
  change divisorClass C hC hCartier hReduced / L.formalClass = 1 ↔ _
  rw [div_eq_one, divisorClass_from_any_atlas C hC hCartier hReduced D hp]

theorem infiniteType_extension_independent (P : Ordinary.PicardTheory C)
    (hmax : Background.CompactReducedNormRigidity X) (hcompact : IsCompact C)
    (L M : Flat.NeighborhoodPresentation C) (he : L.centerClass P = M.centerClass P) :
    InfiniteType C hC hCartier hReduced L ↔ InfiniteType C hC hCartier hReduced M := by
  change divisorClass C hC hCartier hReduced / L.formalClass = 1 ↔
    divisorClass C hC hCartier hReduced / M.formalClass = 1
  rw [L.formalClass_eq M P hmax hC hcompact he]

theorem infiniteType_iff_prepared {J : Type} [Fintype J]
    (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))
    (hP : Geometry.ReducedAnalyticCurve P.Z) (L : Flat.NeighborhoodPresentation P.Z)
    (hp : interior P.Z = ∅) (he : Formal.normalLineClass P = L.formalClass) :
    InfiniteType P.Z hP hCartier hReduced L ↔ Formal.PicardComparisonIsTrivial P hp := by
  rw [infiniteType_iff_any_atlas P.Z hP hCartier hReduced P.scalarDefiningCover hp L,
    Formal.ordinary_cartierClass_prepared]
  change Formal.cartierLineClass P hp = L.formalClass ↔
    Formal.cartierLineClass P hp / Formal.normalLineClass P = 1
  rw [div_eq_one, he]

end
end Ueda.Manuscript
