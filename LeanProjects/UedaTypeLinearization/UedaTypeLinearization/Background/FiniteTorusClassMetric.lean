module
public import UedaTypeLinearization.Background.TorusCircleEquivalence
public import UedaTypeLinearization.Background.FlatClassCompactTopology

/-! Transport of the constructed torus subgroup metric and Euclidean
chart to the actual flat class quotient, with its original topology. -/
@[expose] public section
open Set Topology
namespace Ueda.Flat
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {Z J : Type} [TopologicalSpace Z] [LocallyConnectedSpace Z]
  (V : J → Set Z) (hV : ∀ j, IsOpen (V j))

def euclideanClassMetricOfTorusEmbedding {n : ℕ}
    (f : Class V →* Multiplicative (FlatTorus.Torus n))
    (hf : letI := classTopology V; IsClosedEmbedding f) : EuclideanClassMetric V := by
  letI := classTopology V
  letI : MetricSpace (Class V) := hf.isEmbedding.comapMetricSpace f
  let H := FlatTorus.rangeAddSubgroup f
  have hH : IsClosed (H : Set (FlatTorus.Torus n)) := hf.isClosed_range
  let e := FlatTorus.rangeHomeomorph f hf.isEmbedding
  let c := e.toOpenPartialHomeomorph.trans (FlatTorus.subgroupEuclideanChart H hH)
  have he1 : e 1 = 0 := FlatTorus.rangeEquiv_one f hf.injective
  have hemul (a b : Class V) : e (a*b) = e a + e b :=
    FlatTorus.rangeEquiv_mul f hf.injective a b
  refine {
    metric := inferInstance
    natural_topology := rfl
    compact := class_compactSpace V hV
    topologicalGroup := class_topologicalGroup V
    invariant := ?_
    dimension := Module.finrank ℝ (FlatTorus.subgroupVectorSpace H)
    chart := c
    identity_mem := ?_
    chart_identity := ?_
    local_add := ?_
    local_distance := ?_ }
  · intro a b d
    change dist (f (a*d)).toAdd (f (b*d)).toAdd = dist (f a).toAdd (f b).toAdd
    rw [f.map_mul a d,f.map_mul b d]
    exact dist_add_right _ _ _
  · change (1 : Class V) ∈ Set.univ ∧ e 1 ∈ (FlatTorus.subgroupEuclideanChart H hH).source
    rw [he1]
    exact ⟨Set.mem_univ _,FlatTorus.subgroupEuclideanChart_zero_mem H hH⟩
  · change FlatTorus.subgroupEuclideanChart H hH (e 1) = 0
    rw [he1,FlatTorus.subgroupEuclideanChart_zero]
  · intro a b ha hb hab
    change FlatTorus.subgroupEuclideanChart H hH (e (a*b)) = _
    rw [hemul]
    exact FlatTorus.subgroupEuclideanChart_add H hH ha.2 hb.2 (hemul a b ▸ hab.2)
  · intro a b ha hb
    change dist (e a) (e b) =
      ‖FlatTorus.subgroupEuclideanChart H hH (e a) -
        FlatTorus.subgroupEuclideanChart H hH (e b)‖
    exact FlatTorus.subgroupEuclideanChart_distance H hH ha.2 hb.2

def euclideanClassMetricOfCircleEmbedding {n : ℕ} (f : Class V →* (Fin n → Circle))
    (hf : letI := classTopology V; IsClosedEmbedding f) : EuclideanClassMetric V := by
  letI := classTopology V
  exact euclideanClassMetricOfTorusEmbedding V hV
    ((FlatTorus.torusCircleEquiv n).symm.toMonoidHom.comp f)
    ((FlatTorus.torusCircleHomeomorph n).symm.isClosedEmbedding.comp hf)

end
end Ueda.Flat
