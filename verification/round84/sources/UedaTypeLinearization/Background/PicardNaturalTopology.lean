module
public import UedaTypeLinearization.Background.PicardFullCover

/-! The natural all-cover topology on the actual unitary Picard subgroup
is the topology of a single simply-connected presentation. The inverse
is continuous by the universal property of the existing final topology,
using the actual continuous change-of-cover maps. No metric is needed. -/
@[expose] public section
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Ueda.Ordinary.PicardTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] {C : Set X}
  (P : PicardTheory C)

theorem toUnitary_continuous (A : FlatOpenCover C) :
    @Continuous _ _ (Flat.classTopology (A.center C)) (unitaryTopology P)
      (P.toUnitary A.domain A.isOpen A.covers) := by
  letI (A : FlatOpenCover C) : TopologicalSpace (Flat.Class (A.center C)) :=
    Flat.classTopology (A.center C)
  letI : TopologicalSpace (AllFlatPresentations C) := allFlatTopology C
  letI : TopologicalSpace P.UnitaryClass := unitaryTopology P
  exact (show Continuous (allFlatToUnitary P) from continuous_coinduced_rng).comp
    (continuous_sigmaMk (i := A))

variable [LocallyPathConnectedSpace C] (B : FlatOpenCover C)
  (hB : ∀ b, SimplyConnectedSpace (B.center C b))
  (hinj : Function.Injective (P.toUnitary B.domain B.isOpen B.covers))

def fullClassEquiv : Flat.Class (B.center C) ≃* P.UnitaryClass :=
  MulEquiv.ofBijective (P.toUnitary B.domain B.isOpen B.covers)
    ⟨hinj, P.toUnitary_surjective_of_simplyConnected B hB⟩

theorem fullClassEquiv_apply (q : Flat.Class (B.center C)) :
    P.fullClassEquiv B hB hinj q = P.toUnitary B.domain B.isOpen B.covers q := rfl

theorem fullClassEquiv_symm_toUnitary (A : FlatOpenCover C) (q : Flat.Class (A.center C)) :
    (P.fullClassEquiv B hB hinj).symm (P.toUnitary A.domain A.isOpen A.covers q) =
      coverComparison A B hB q := by
  apply (P.fullClassEquiv B hB hinj).injective
  rw [MulEquiv.apply_symm_apply, P.fullClassEquiv_apply]
  exact (P.toUnitary_coverComparison A B hB q).symm

theorem fullClassEquiv_symm_continuous :
    @Continuous _ _ (unitaryTopology P) (Flat.classTopology (B.center C))
      (P.fullClassEquiv B hB hinj).symm := by
  letI (A : FlatOpenCover C) : TopologicalSpace (Flat.Class (A.center C)) :=
    Flat.classTopology (A.center C)
  letI : TopologicalSpace (AllFlatPresentations C) := allFlatTopology C
  letI : TopologicalSpace P.UnitaryClass := unitaryTopology P
  apply continuous_coinduced_dom.mpr
  change Continuous (fun q : AllFlatPresentations C =>
    (P.fullClassEquiv B hB hinj).symm (allFlatToUnitary P q))
  apply continuous_sigma
  intro A
  have he : (fun q : Flat.Class (A.center C) =>
      (P.fullClassEquiv B hB hinj).symm (allFlatToUnitary P ⟨A,q⟩)) =
      coverComparison A B hB := funext (P.fullClassEquiv_symm_toUnitary B hB hinj A)
  rw [he]
  exact coverComparison_continuous A B hB

def fullClassHomeomorph :
    letI := Flat.classTopology (B.center C)
    letI := unitaryTopology P
    Flat.Class (B.center C) ≃ₜ P.UnitaryClass := by
  letI := Flat.classTopology (B.center C)
  letI := unitaryTopology P
  exact {
    toEquiv := (P.fullClassEquiv B hB hinj).toEquiv
    continuous_toFun := P.toUnitary_continuous B
    continuous_invFun := P.fullClassEquiv_symm_continuous B hB hinj }

include hB hinj in
theorem unitary_compactSpace :
    letI := unitaryTopology P
    CompactSpace P.UnitaryClass := by
  letI := Flat.classTopology (B.center C)
  letI := unitaryTopology P
  letI := Flat.class_compactSpace (B.center C) B.center_isOpen
  exact (P.fullClassHomeomorph B hB hinj).compactSpace

include hB hinj in
theorem unitary_t2Space :
    letI := unitaryTopology P
    T2Space P.UnitaryClass := by
  letI := Flat.classTopology (B.center C)
  letI := unitaryTopology P
  letI := Flat.class_t2Space (B.center C) B.center_isOpen
  exact (P.fullClassHomeomorph B hB hinj).symm.isEmbedding.t2Space

include hB hinj in
theorem unitary_topologicalGroup :
    letI := unitaryTopology P
    IsTopologicalGroup P.UnitaryClass := by
  letI := Flat.classTopology (B.center C)
  letI := unitaryTopology P
  letI := Flat.class_topologicalGroup (B.center C)
  exact Topology.IsInducing.isTopologicalGroup (P.fullClassEquiv B hB hinj).symm
    (P.fullClassHomeomorph B hB hinj).symm.isInducing

end
end Ueda.Ordinary.PicardTheory
