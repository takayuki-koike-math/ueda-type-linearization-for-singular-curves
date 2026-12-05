module

public import UedaTypeLinearization.ManuscriptDefiningAssembly

/-! Ordinary sheaf continuity along a compact analytic subset.
Source: ANNS v1.2, Lemma II.3.115, Example II.3.117 (printed p.323,
PDF p.341); compatible triangulation Theorem III.2.55 and Remark
III.2.56 (printed pp.431-432, PDF pp.449-450).

This is a named classical premise, as authorized for Chapters I--III.
It only extends a locally constant U(1) cocycle after a finite open
refinement. It contains no conormal frame, holomorphic linearization,
formal comparison, extension estimate, or small-divisor estimate. -/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flat
variable {X Λ : Type} [TopologicalSpace X]

structure NeighborhoodCocycleExtension (C : Set X) (V : Λ → Set X)
    (t : Cocycle (fun a => (Subtype.val : C → X) ⁻¹' V a)) (R : Type) where
  domain : R → Set X
  isOpen : ∀ r, IsOpen (domain r)
  source : R → Λ
  subordinate : ∀ r, domain r ⊆ V (source r)
  covers : C ⊆ ⋃ r, domain r
  transition : Cocycle domain
  agrees : ∀ r s (x : C) (hr : (x : X) ∈ domain r) (hs : (x : X) ∈ domain s),
    transition.toComplex domain r s x =
      t.toComplex (fun a => (Subtype.val : C → X) ⁻¹' V a) (source r) (source s) x

end Flat

namespace Background

/-- Classical extension of locally constant cocycles, with refinement.
Exact agreement of cocycles follows by extending the flat comparison
0-cochain and shrinking, as in Lemma II.3.115. -/
def SurfaceFlatNeighborhoodExtension (X : Type) [TopologicalSpace X]
    [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] : Prop :=
  ∀ (C : Set X), Geometry.ReducedAnalyticCurve C → IsCompact C →
    ∀ (Λ : Type) (V : Λ → Set X), (∀ a, IsOpen (V a)) → (C ⊆ ⋃ a, V a) →
      ∀ t : Flat.Cocycle (fun a => (Subtype.val : C → X) ⁻¹' V a),
        ∃ (R : Type) (_ : Fintype R), Nonempty (Flat.NeighborhoodCocycleExtension C V t R)

end Background
end
end Ueda
