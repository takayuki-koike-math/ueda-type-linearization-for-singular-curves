module
public import UedaTypeLinearization.Background.CompactHolomorphicNormRigidity
public import UedaTypeLinearization.Background.CompactReducedMaximum
public import UedaTypeLinearization.CoverConstruction.NormalizationGeometry

/-! C10 follows from the existing qualitative normalization input C12.
The normalization need not be injective. Local constancy descends using
the quotient topology of a proper surjection. No estimate is assumed. -/

@[expose] public section
open Set Filter Topology
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem Background.compactReducedNormRigidity_of_normalization
    (hNormalization : Background.ReducedCurveNormalization X) :
    Background.CompactReducedNormRigidity X := by
  intro C hC hcompact J V hV hcover f hf hnorm
  obtain ⟨N⟩ := hNormalization C hC
  let := N.compactSpace hcompact
  let m : N.Source → X := fun y => (N.map y).val
  let U : J → Set N.Source := fun j => m ⁻¹' V j
  let g : J → N.Source → ℂ := fun j y => f j (m y)
  have hU : ∀ j, IsOpen (U j) := fun j => (hV j).preimage N.holomorphic.continuous
  have hUcover : ∀ y, ∃ j, y ∈ U j := by
    intro y
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover (N.map y).property)
    exact ⟨j, hj⟩
  have hg : ∀ j, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g j) (U j) := by
    intro j y hy
    obtain ⟨W, hW, hmW, a, ha, hagree⟩ := hf j (m y) ⟨(N.map y).property, hy⟩
    have hma := (ha.contMDiffAt (hW.mem_nhds hmW)).comp y N.holomorphic.contMDiffAt
    have heq : g j =ᶠ[𝓝 y] a ∘ m := by
      filter_upwards [(hU j).mem_nhds hy,
        N.holomorphic.continuous.continuousAt.preimage_mem_nhds (hW.mem_nhds hmW)] with z hz hzW
      exact (hagree ⟨⟨(N.map z).property, hz⟩, hzW⟩).symm
    exact ((hma.mdifferentiableAt (by simp)).congr_of_eventuallyEq heq).mdifferentiableWithinAt
  have hgnorm : ∀ j k y, y ∈ U j → y ∈ U k → ‖g j y‖ = ‖g k y‖ := by
    intro j k y hyj hyk
    exact hnorm j k (m y) ⟨(N.map y).property, hyj⟩ ⟨(N.map y).property, hyk⟩
  have hrigid := compact_holomorphic_norm_cover_rigidity U hU hUcover g hg hgnorm
  have hquot : IsQuotientMap N.map := N.proper.isClosedMap.isQuotientMap
    N.proper.continuous N.surjective
  intro j S
  let A : Set C := {x | x.val ∈ V j ∧ f j x.val ∈ S}
  have hpre : IsOpen (N.map ⁻¹' A) := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    filter_upwards [(hU j).mem_nhds hy.1, hrigid j y hy.1] with z hz hze
    exact ⟨hz, by change g j z ∈ S; rw [hze]; exact hy.2⟩
  have hA : IsOpen A := hquot.isOpen_preimage.mp hpre
  let incl : ↥(C ∩ V j) → C := fun x => ⟨x.val, x.property.1⟩
  have hi : Continuous incl := continuous_subtypeVal.subtype_mk (fun x => x.property.1)
  have hopen := hA.preimage hi
  convert hopen using 1
  ext x
  change f j x.val ∈ S ↔ x.val ∈ V j ∧ f j x.val ∈ S
  exact ⟨fun hx => ⟨x.property.2, hx⟩, fun hx => hx.2⟩

end
end Ueda
