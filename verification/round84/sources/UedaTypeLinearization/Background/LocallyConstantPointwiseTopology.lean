module
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Algebra.Group.Basic

/-! Pointwise topology, rather than a discrete topology on U(1).
On a locally connected domain the locally constant functions form a
closed subspace of the full product. Arbitrarily many components are allowed. -/
@[expose] public section
open Set Topology
namespace Ueda.PointwiseLC
noncomputable section
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

def topology : TopologicalSpace (LocallyConstant A B) :=
  TopologicalSpace.induced ((↑) : LocallyConstant A B → (A → B)) inferInstance

theorem locallyConstant_iff_components [LocallyConnectedSpace A] (f : A → B) :
    IsLocallyConstant f ↔ ∀ x y, y ∈ connectedComponent x → f y = f x := by
  constructor
  · intro hf x y hy
    exact hf.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy mem_connectedComponent
  · exact IsLocallyConstant.of_constant_on_connected_components

theorem isClosed_locallyConstant [LocallyConnectedSpace A] [T2Space B] :
    IsClosed {f : A → B | IsLocallyConstant f} := by
  simp only [locallyConstant_iff_components, setOf_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply y) (continuous_apply x)

theorem coe_isClosedEmbedding [LocallyConnectedSpace A] [T2Space B] :
    letI := topology (A := A) (B := B)
    IsClosedEmbedding ((↑) : LocallyConstant A B → (A → B)) := by
  letI := topology (A := A) (B := B)
  refine ⟨⟨⟨rfl⟩, LocallyConstant.coe_injective⟩, ?_⟩
  convert (isClosed_locallyConstant (A := A) (B := B)) using 1
  ext f
  constructor
  · rintro ⟨g, rfl⟩; exact g.isLocallyConstant
  · intro hf; exact ⟨⟨f, hf⟩, rfl⟩

theorem compactSpace [LocallyConnectedSpace A] [T2Space B] [CompactSpace B] :
    letI := topology (A := A) (B := B)
    CompactSpace (LocallyConstant A B) := by
  letI := topology (A := A) (B := B)
  exact (coe_isClosedEmbedding (A := A) (B := B)).compactSpace

theorem continuous_eval (x : A) :
    letI := topology (A := A) (B := B)
    Continuous (fun f : LocallyConstant A B => f x) := by
  letI := topology (A := A) (B := B)
  exact (continuous_apply x).comp continuous_induced_dom

theorem topologicalGroup [Group B] [IsTopologicalGroup B] :
    letI := topology (A := A) (B := B)
    IsTopologicalGroup (LocallyConstant A B) := by
  letI := topology (A := A) (B := B)
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · apply continuous_induced_rng.mpr
    apply continuous_pi
    intro x
    exact ((continuous_eval x).comp continuous_fst).mul
      ((continuous_eval x).comp continuous_snd)
  · apply continuous_induced_rng.mpr
    apply continuous_pi
    intro x
    exact (continuous_eval x).inv

end
end Ueda.PointwiseLC
