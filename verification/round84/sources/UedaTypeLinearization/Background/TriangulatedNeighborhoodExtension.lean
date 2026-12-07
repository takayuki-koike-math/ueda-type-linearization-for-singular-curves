module
public import UedaTypeLinearization.Background.FlatNeighborhoodExtensionDerived
public import UedaTypeLinearization.Background.PicardFullCover

/-! The new extension theorem can be made subordinate to the actual
ambient star cover from Round76. Only the supplied triangulation data are
used here; neither an ambient retraction nor a relative triangulation of
the surface is assumed. -/
@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda.Ordinary.TriangulatedPicard
noncomputable section
variable {X J : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] {C : Set X}

/-- Retain the original cocycle and obtain an ambient extension subordinate
both to its original cover and to the previously constructed finite star cover. -/
theorem neighborhoodExtension_on_stars (T : Ueda.Topology.FiniteTriangulation C)
    (hC : IsCompact C) (U : J → Set X) (hU : ∀ j, IsOpen (U j))
    (hc : C ⊆ ⋃ j, U j)
    (t : Flat.Cocycle (fun j => (Subtype.val : C → X) ⁻¹' U j)) :
    ∃ (R : Type) (_ : Fintype R) (H : Flat.NeighborhoodCocycleExtension C U t R)
      (f : R → Fin T.vertices), ∀ r, H.domain r ⊆ domain T (f r) :=
  Flat.neighborhoodCocycleExtension_refining C hC U hU hc
    (cover T).domain (cover T).isOpen (cover T).covers t

end
end Ueda.Ordinary.TriangulatedPicard
