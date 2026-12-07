module
public import UedaTypeLinearization.Background.LocallyConstantPointwiseTopology
public import UedaTypeLinearization.Background.SmoothUedaEstimate
public import Mathlib.Topology.Algebra.Group.Quotient

/-! The actual pointwise cocycle quotient is a compact Hausdorff
topological group on any open cover of a locally connected space.
No finite-cover, compact-base, character-classification, or metric
assumption is needed for this topological part. -/
@[expose] public section
open Set Topology
namespace Ueda.Flat
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {Z J : Type} [TopologicalSpace Z] (V : J → Set Z)

local instance (A : Type) [TopologicalSpace A] : TopologicalSpace (LocallyConstant A Circle) :=
  PointwiseLC.topology

local instance (A : Type) [TopologicalSpace A] : IsTopologicalGroup (LocallyConstant A Circle) :=
  PointwiseLC.topologicalGroup

local instance (A : Type) [TopologicalSpace A] [LocallyConnectedSpace A] :
    CompactSpace (LocallyConstant A Circle) := PointwiseLC.compactSpace

local instance (A : Type) [TopologicalSpace A] : T2Space (LocallyConstant A Circle) :=
  (show IsEmbedding ((↑) : LocallyConstant A Circle → (A → Circle)) from
    ⟨⟨rfl⟩, LocallyConstant.coe_injective⟩).t2Space

def cochainTopology : TopologicalSpace (Cochain V) := inferInstance

theorem cocycleTopology_eq_subtype :
    cocycleTopology V = (inferInstance : TopologicalSpace (Cocycle V)) := by
  have hi : IsInducing (fun t : Cocycle V => fun j k (x : ↥(V j ∩ V k)) => t.val j k x) :=
    (IsInducing.piMap (fun j => IsInducing.piMap (fun k =>
      (show IsInducing ((↑) : LocallyConstant ↥(V j ∩ V k) Circle → (↥(V j ∩ V k) → Circle))
        from ⟨rfl⟩)))).comp IsInducing.subtypeVal
  exact hi.eq_induced.symm

theorem cocycleGroup_isClosed : IsClosed (cocycleGroup V : Set (OverlapFamily V)) := by
  change IsClosed {t : OverlapFamily V | ∀ j k l x (hj : x ∈ V j) (hk : x ∈ V k) (hl : x ∈ V l),
    t j k ⟨x, hj, hk⟩ * t k l ⟨x, hk, hl⟩ = t j l ⟨x, hj, hl⟩}
  simp only [setOf_forall]
  refine isClosed_iInter fun j => isClosed_iInter fun k => isClosed_iInter fun l =>
    isClosed_iInter fun x => isClosed_iInter fun hj => isClosed_iInter fun hk =>
    isClosed_iInter fun hl => ?_
  have he (a b : J) (z : ↥(V a ∩ V b)) : Continuous (fun t : OverlapFamily V => t a b z) :=
    (PointwiseLC.continuous_eval z).comp ((continuous_apply b).comp (continuous_apply a))
  exact isClosed_eq ((he j k ⟨x, hj, hk⟩).mul (he k l ⟨x, hk, hl⟩)) (he j l ⟨x, hj, hl⟩)

theorem cocycle_compactSpace [LocallyConnectedSpace Z] (hV : ∀ j, IsOpen (V j)) :
    letI := cocycleTopology V
    CompactSpace (Cocycle V) := by
  rw [cocycleTopology_eq_subtype]
  letI (j k : J) : LocallyConnectedSpace ↥(V j ∩ V k) :=
    ((hV j).inter (hV k)).locallyConnectedSpace
  exact isCompact_iff_compactSpace.mp (cocycleGroup_isClosed V).isCompact

theorem cocycle_topologicalGroup :
    letI := cocycleTopology V
    IsTopologicalGroup (Cocycle V) := by
  rw [cocycleTopology_eq_subtype]
  infer_instance

theorem cocycle_t2Space :
    letI := cocycleTopology V
    T2Space (Cocycle V) := by
  rw [cocycleTopology_eq_subtype]
  infer_instance

theorem cochain_compactSpace [LocallyConnectedSpace Z] (hV : ∀ j, IsOpen (V j)) :
    letI := cochainTopology V
    CompactSpace (Cochain V) := by
  letI (j : J) : LocallyConnectedSpace (V j) := (hV j).locallyConnectedSpace
  exact inferInstance

theorem coboundary_continuous :
    @Continuous (Cochain V) (Cocycle V) (cochainTopology V) (cocycleTopology V) (coboundary V) := by
  have he (a : J) (z : V a) : Continuous (fun u : Cochain V => u a z) :=
    (PointwiseLC.continuous_eval z).comp (continuous_apply a)
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro j
  apply continuous_pi
  intro k
  apply continuous_pi
  intro x
  change Continuous (fun u : Cochain V => u j ⟨x.val, x.property.1⟩ / u k ⟨x.val, x.property.2⟩)
  simp only [div_eq_mul_inv]
  exact continuous_mul.comp
    ((he j ⟨x.val, x.property.1⟩).prodMk (continuous_inv.comp (he k ⟨x.val, x.property.2⟩)))

theorem gaugeSubgroup_isClosed [LocallyConnectedSpace Z] (hV : ∀ j, IsOpen (V j)) :
    letI := cocycleTopology V
    IsClosed (gaugeSubgroup V : Set (Cocycle V)) := by
  letI := cocycleTopology V
  letI := cochainTopology V
  letI := cochain_compactSpace V hV
  letI := cocycle_t2Space V
  exact (isCompact_range (coboundary_continuous V)).isClosed

theorem class_compactSpace [LocallyConnectedSpace Z] (hV : ∀ j, IsOpen (V j)) :
    letI := classTopology V
    CompactSpace (Class V) := by
  letI := cocycleTopology V
  letI := cocycle_compactSpace V hV
  exact inferInstanceAs (CompactSpace (Cocycle V ⧸ gaugeSubgroup V))

theorem class_topologicalGroup :
    letI := classTopology V
    IsTopologicalGroup (Class V) := by
  letI := cocycleTopology V
  letI := cocycle_topologicalGroup V
  exact inferInstanceAs (IsTopologicalGroup (Cocycle V ⧸ gaugeSubgroup V))

theorem class_t2Space [LocallyConnectedSpace Z] (hV : ∀ j, IsOpen (V j)) :
    letI := classTopology V
    T2Space (Class V) := by
  letI := cocycleTopology V
  letI := cocycle_topologicalGroup V
  letI : IsClosed (gaugeSubgroup V : Set (Cocycle V)) := gaugeSubgroup_isClosed V hV
  exact inferInstanceAs (T2Space (Cocycle V ⧸ gaugeSubgroup V))

end
end Ueda.Flat
