module
public import UedaTypeLinearization.Normalization.SurfaceEquivalence

/-! Reduced analytic curves in a nonsingular complex surface are locally
path-connected, proved using finite parametrizations, without C12 or A04. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology Manifold ContDiff
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem isOpenMap_curveInclusion {X : Type} [TopologicalSpace X]
    (C V : Set X) (hV : IsOpen V) :
    IsOpenMap (fun q : ↥(C ∩ V) => (⟨q.val, q.property.1⟩ : C)) := by
  intro A hA
  obtain ⟨W, hW, he⟩ := isOpen_induced_iff.mp hA
  have himage : (fun q : ↥(C ∩ V) => (⟨q.val, q.property.1⟩ : C)) '' A =
      Subtype.val ⁻¹' (V ∩ W) := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property.2, show z ∈ Subtype.val ⁻¹' W from he.symm ▸ hz⟩
    · intro hq
      refine ⟨⟨q.val, q.property, hq.1⟩, ?_, rfl⟩
      exact he ▸ hq.2
  rw [himage]
  exact (hV.inter hW).preimage continuous_subtypeVal

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

theorem reducedCurve_locallyPathConnectedSpace (C : Set X)
    (hC : Geometry.ReducedAnalyticCurve C) : LocallyPathConnectedSpace C := by
  choose S hS using fun p : C => exists_surfaceModel_within C hC p.val p.property
    Set.univ isOpen_univ (mem_univ p.val)
  let Y := (p : C) × ↥(C ∩ (S p).domain)
  let m : Y → C := fun q => ⟨q.2.val, q.2.property.1⟩
  letI (p : C) : LocallyPathConnectedSpace ↥(C ∩ (S p).domain) := (S p).locallyPathConnected_domain
  have hm : Continuous m := by
    apply continuous_sigma
    intro p
    exact continuous_subtypeVal.subtype_mk _
  have hs : Function.Surjective m := by
    intro p
    exact ⟨⟨p, ⟨p.val, p.property, (S p).center_mem_domain⟩⟩, rfl⟩
  have ho : IsOpenMap m := by
    intro A hA
    have he : m '' A = ⋃ p : C,
        (fun q : ↥(C ∩ (S p).domain) => (⟨q.val, q.property.1⟩ : C)) ''
          ((fun q => (⟨p, q⟩ : Y)) ⁻¹' A) := by
      ext q
      simp only [mem_image, mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨⟨p, z⟩, hz, rfl⟩
        exact ⟨p, z, hz, rfl⟩
      · rintro ⟨p, z, hz, rfl⟩
        exact ⟨⟨p, z⟩, hz, rfl⟩
    rw [he]
    apply isOpen_iUnion
    intro p
    exact isOpenMap_curveInclusion C (S p).domain (S p).domain_open _
      ((isOpen_sigma_iff.mp hA) p)
  exact (ho.isQuotientMap hm hs).locallyPathConnectedSpace

end
end Ueda.Normalization
