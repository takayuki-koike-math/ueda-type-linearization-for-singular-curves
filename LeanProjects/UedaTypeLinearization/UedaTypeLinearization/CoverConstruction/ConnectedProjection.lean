module

public import UedaTypeLinearization.SubordinateCoefficientAssembly
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Maps.Proper.Basic

/-! A closed projection with one singleton fibre is connected if it is
locally open away from that fibre. This will be applied to the actual
bounded Weierstrass zero locus, retaining its original extension domain. -/

@[expose] public section
open Set Filter TopologicalSpace Metric
open scoped Topology Manifold ContDiff
namespace Ueda.Cover
noncomputable section

theorem closedMap_bounded_zero_projection
    {B F : Type*} [TopologicalSpace B] [TopologicalSpace F]
    (N : Set (B × F)) (hN : IsClosed N) (K : Set F) (hK : IsCompact K)
    (hbound : ∀ z ∈ N, z.2 ∈ K) :
    IsClosedMap (fun z : N => z.val.1) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  intro U hU
  obtain ⟨D, hD, hUD⟩ := isClosed_induced_iff.mp hU
  let i : B × K → B × F := fun z => (z.1, z.2.val)
  have hi : Continuous i := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have he : (fun z : N => z.val.1) '' U = Prod.fst '' (i ⁻¹' (N ∩ D)) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(z.val.1, ⟨z.val.2, hbound z.val z.property⟩), ⟨z.property, ?_⟩, rfl⟩
      rw [← hUD] at hz
      exact hz
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨i z, hz.1⟩, ?_, rfl⟩
      exact show (⟨i z, hz.1⟩ : N) ∈ U from hUD ▸ hz.2
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ ((hN.inter hD).preimage hi)

theorem preconnected_of_closed_projection
    {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B] [PreconnectedSpace B]
    (π : Y → B) (o : Y) (hclosed : IsClosedMap π)
    (hfibre : ∀ y, π y = π o → y = o)
    (hopen : ∀ U : Set Y, IsOpen U → (∀ y ∈ U, π y ≠ π o) → IsOpen (π '' U)) :
    PreconnectedSpace Y := by
  have hempty : ∀ U : Set Y, IsClopen U → o ∉ U → U = ∅ := by
    intro U hU ho
    have hi : IsClopen (π '' U) := ⟨hclosed U hU.1, hopen U hU.2
      (fun y hy he => ho (hfibre y he ▸ hy))⟩
    rcases isClopen_iff.mp hi with h | h
    · exact Set.image_eq_empty.mp h
    · have hm : π o ∈ π '' U := h ▸ mem_univ _
      obtain ⟨y, hy, he⟩ := hm
      exact False.elim (ho (hfibre y he ▸ hy))
  apply preconnectedSpace_iff_clopen.mpr
  intro U hU
  by_cases ho : o ∈ U
  · right
    have he := hempty Uᶜ hU.compl (by simpa using ho)
    simpa using congrArg (fun s : Set Y => sᶜ) he
  · exact Or.inl (hempty U hU ho)

end
end Ueda.Cover

namespace Ueda.Extension.RegularProductChart
noncomputable section
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X}

theorem center_connected (P : RegularProductChart C) : IsConnected P.center := by
  rw [P.center_eq_image]
  apply ((convex_ball P.baseCenter P.baseRadius).isConnected
    ⟨P.baseCenter, mem_ball_self P.base_pos⟩).image
  exact fun z hz => (P.continuousAt_inverse_zero hz).comp₂ continuousAt_id continuousAt_const |>.continuousWithinAt

end
end Ueda.Extension.RegularProductChart
