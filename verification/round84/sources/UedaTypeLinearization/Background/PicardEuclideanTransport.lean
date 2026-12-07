module
public import UedaTypeLinearization.Background.PicardNaturalTopology

/-! Both directions of Euclidean metric transport along the actual
classifying group homeomorphism. The original quotient topologies and
the exact local norm-distance identities are retained. -/
@[expose] public section
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Ueda.Ordinary.PicardTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] {C : Set X}
  [LocallyPathConnectedSpace C] (P : PicardTheory C) (B : FlatOpenCover C)
  (hB : ∀ b, SimplyConnectedSpace (B.center C b))
  (hinj : Function.Injective (P.toUnitary B.domain B.isOpen B.covers))

def fullClassHomeomorphForMetric (d : EuclideanPicardMetric P) :
    letI := Flat.classTopology (B.center C)
    letI := d.metric
    Flat.Class (B.center C) ≃ₜ P.UnitaryClass := by
  letI := Flat.classTopology (B.center C)
  letI := d.metric
  exact {
    toEquiv := (P.fullClassEquiv B hB hinj).toEquiv
    continuous_toFun := by
      exact (congrArg (fun t : TopologicalSpace P.UnitaryClass =>
        @Continuous _ _ (Flat.classTopology (B.center C)) t
          (P.fullClassEquiv B hB hinj)) d.natural_topology).mpr
            (P.toUnitary_continuous B)
    continuous_invFun := by
      exact (congrArg (fun t : TopologicalSpace P.UnitaryClass =>
        @Continuous _ _ t (Flat.classTopology (B.center C))
          (P.fullClassEquiv B hB hinj).symm) d.natural_topology).mpr
            (P.fullClassEquiv_symm_continuous B hB hinj) }

def pullbackPicardMetric (d : EuclideanPicardMetric P) :
    Flat.EuclideanClassMetric (B.center C) := by
  letI := Flat.classTopology (B.center C)
  letI := d.metric
  let e := P.fullClassHomeomorphForMetric B hB hinj d
  letI : MetricSpace (Flat.Class (B.center C)) := e.isEmbedding.comapMetricSpace e
  let c := e.toOpenPartialHomeomorph.trans d.chart
  have he1 : e 1 = 1 := (P.fullClassEquiv B hB hinj).map_one
  have hemul (a b : Flat.Class (B.center C)) : e (a*b) = e a * e b :=
    (P.fullClassEquiv B hB hinj).map_mul a b
  refine {
    metric := inferInstance
    natural_topology := rfl
    compact := Flat.class_compactSpace (B.center C) B.center_isOpen
    topologicalGroup := Flat.class_topologicalGroup (B.center C)
    invariant := ?_
    dimension := d.dimension
    chart := c
    identity_mem := ?_
    chart_identity := ?_
    local_add := ?_
    local_distance := ?_ }
  · intro a b z
    change dist (e (a*z)) (e (b*z)) = dist (e a) (e b)
    rw [hemul,hemul]
    exact d.invariant _ _ _
  · change (1 : Flat.Class (B.center C)) ∈ Set.univ ∧ e 1 ∈ d.chart.source
    rw [he1]
    exact ⟨Set.mem_univ _,d.identity_mem⟩
  · change d.chart (e 1) = 0
    rw [he1,d.chart_identity]
  · intro a b ha hb hab
    change d.chart (e (a*b)) = d.chart (e a) + d.chart (e b)
    rw [hemul]
    exact d.local_add _ _ ha.2 hb.2 (hemul a b ▸ hab.2)
  · intro a b ha hb
    change dist (e a) (e b) = ‖d.chart (e a) - d.chart (e b)‖
    exact d.local_distance _ _ ha.2 hb.2

theorem pullbackPicardMetric_isometry (d : EuclideanPicardMetric P) :
    letI := (P.pullbackPicardMetric B hB hinj d).metric
    letI := d.metric
    Isometry (P.toUnitary B.domain B.isOpen B.covers) := by
  letI := (P.pullbackPicardMetric B hB hinj d).metric
  letI := d.metric
  apply Isometry.of_dist_eq
  intro x y
  rfl

def fullCoverForMetric [Fintype B.Index] (d : EuclideanPicardMetric P) :
    FullEuclideanCover P d where
  cover := B
  sourceMetric := P.pullbackPicardMetric B hB hinj d
  onto := P.toUnitary_surjective_of_simplyConnected B hB
  isometry := P.pullbackPicardMetric_isometry B hB hinj d

def fullClassHomeomorphForSourceMetric (Q : Flat.EuclideanClassMetric (B.center C)) :
    letI := Q.metric
    letI := unitaryTopology P
    Flat.Class (B.center C) ≃ₜ P.UnitaryClass := by
  letI := Q.metric
  letI := unitaryTopology P
  exact {
    toEquiv := (P.fullClassEquiv B hB hinj).toEquiv
    continuous_toFun := by
      exact (congrArg (fun t : TopologicalSpace (Flat.Class (B.center C)) =>
        @Continuous _ _ t (unitaryTopology P)
          (P.fullClassEquiv B hB hinj)) Q.natural_topology).mpr
            (P.toUnitary_continuous B)
    continuous_invFun := by
      exact (congrArg (fun t : TopologicalSpace (Flat.Class (B.center C)) =>
        @Continuous _ _ (unitaryTopology P) t
          (P.fullClassEquiv B hB hinj).symm) Q.natural_topology).mpr
            (P.fullClassEquiv_symm_continuous B hB hinj) }

def metricOfFullCover (Q : Flat.EuclideanClassMetric (B.center C)) : EuclideanPicardMetric P := by
  letI := Q.metric
  letI := unitaryTopology P
  let e := P.fullClassHomeomorphForSourceMetric B hB hinj Q
  letI : MetricSpace P.UnitaryClass := e.symm.isEmbedding.comapMetricSpace e.symm
  let c := e.symm.toOpenPartialHomeomorph.trans Q.chart
  have he1 : e.symm 1 = 1 := (P.fullClassEquiv B hB hinj).symm.map_one
  have hemul (a b : P.UnitaryClass) : e.symm (a*b) = e.symm a * e.symm b :=
    (P.fullClassEquiv B hB hinj).symm.map_mul a b
  refine {
    metric := inferInstance
    natural_topology := rfl
    compact := P.unitary_compactSpace B hB hinj
    topologicalGroup := P.unitary_topologicalGroup B hB hinj
    invariant := ?_
    dimension := Q.dimension
    chart := c
    identity_mem := ?_
    chart_identity := ?_
    local_add := ?_
    local_distance := ?_ }
  · intro a b z
    change dist (e.symm (a*z)) (e.symm (b*z)) = dist (e.symm a) (e.symm b)
    rw [hemul,hemul]
    exact Q.invariant _ _ _
  · change (1 : P.UnitaryClass) ∈ Set.univ ∧ e.symm 1 ∈ Q.chart.source
    rw [he1]
    exact ⟨Set.mem_univ _,Q.identity_mem⟩
  · change Q.chart (e.symm 1) = 0
    rw [he1,Q.chart_identity]
  · intro a b ha hb hab
    change Q.chart (e.symm (a*b)) = Q.chart (e.symm a) + Q.chart (e.symm b)
    rw [hemul]
    exact Q.local_add _ _ ha.2 hb.2 (hemul a b ▸ hab.2)
  · intro a b ha hb
    change dist (e.symm a) (e.symm b) = ‖Q.chart (e.symm a) - Q.chart (e.symm b)‖
    exact Q.local_distance _ _ ha.2 hb.2

theorem metricOfFullCover_isometry (Q : Flat.EuclideanClassMetric (B.center C)) :
    letI := Q.metric
    letI := (P.metricOfFullCover B hB hinj Q).metric
    Isometry (P.toUnitary B.domain B.isOpen B.covers) := by
  letI := Q.metric
  letI := (P.metricOfFullCover B hB hinj Q).metric
  apply Isometry.of_dist_eq
  intro x y
  change dist ((P.fullClassEquiv B hB hinj).symm (P.fullClassEquiv B hB hinj x))
    ((P.fullClassEquiv B hB hinj).symm (P.fullClassEquiv B hB hinj y)) = dist x y
  rw [MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply]

end
end Ueda.Ordinary.PicardTheory
