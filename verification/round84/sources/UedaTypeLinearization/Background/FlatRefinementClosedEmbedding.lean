module
public import UedaTypeLinearization.Background.FlatClassCompactTopology

/-! The class map of an actual open refinement is a closed embedding
for the original quotient topologies. This separates the topology
comparison from any choice of Euclidean metric. -/
@[expose] public section
open Set Topology
namespace Ueda.Flat
noncomputable section
variable {Z Y J L : Type} [TopologicalSpace Z] [TopologicalSpace Y]
  [LocallyConnectedSpace Z] [LocallyConnectedSpace Y]
variable (V : J → Set Z) (W : L → Set Y)

theorem Refinement.pullClass_isClosedEmbedding (P : Refinement V W)
    (e : Y ≃ₜ Z) (he : ∀ y, P.map y = e y)
    (hV : ∀ j, IsOpen (V j)) (hW : ∀ l, IsOpen (W l))
    (hcover : ∀ y, ∃ l, y ∈ W l) :
    letI := classTopology V
    letI := classTopology W
    IsClosedEmbedding (P.pullClass V W) := by
  letI := classTopology V
  letI := classTopology W
  letI := class_compactSpace V hV
  letI := class_t2Space W hW
  exact (P.continuous_pullClass V W).isClosedEmbedding
    (P.pullClass_injective V W e he hW hcover)

end
end Ueda.Flat
