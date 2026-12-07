module
public import UedaTypeLinearization.Background.SimplicialCharacterTopology
public import UedaTypeLinearization.Background.LojasiewiczTriangulation

/-! From an ordinary finite triangulation to an actual closed embedding
of every open-cover flat class group into a finite torus. The original
pointwise cocycle quotient topology is used on every cover. -/
@[expose] public section
open Set Topology
namespace Ueda.Flat
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {Z Y J : Type} [TopologicalSpace Z] [TopologicalSpace Y]
  (V : J → Set Z) (e : Y ≃ₜ Z)

def homeoClassHomeomorph :
    letI := classTopology V
    letI := classTopology (fun j => e ⁻¹' V j)
    Class V ≃ₜ Class (fun j => e ⁻¹' V j) := by
  letI := classTopology V
  letI := classTopology (fun j => e ⁻¹' V j)
  exact {
    toEquiv := (homeoClassEquiv V e).toEquiv
    continuous_toFun := (homeoRefinement V e).continuous_pullClass _ _
    continuous_invFun := (inverseHomeoRefinement V e).continuous_pullClass _ _ }

end
end Ueda.Flat

namespace Ueda.Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {Z J : Type} [TopologicalSpace Z] [LocallyPathConnectedSpace Z]
  (T : FiniteTriangulation Z) (V : J → Set Z)

include T in
theorem FiniteTriangulation.flatClass_finiteTorus_embedding
    (hV : ∀ j, IsOpen (V j)) (hc : ∀ x, ∃ j, x ∈ V j) :
    letI := Flat.classTopology V
    ∃ (m : ℕ) (f : Flat.Class V →* (Fin m → Circle)), IsClosedEmbedding f := by
  letI := Flat.classTopology V
  letI := Flat.classTopology T.star
  letI := Flat.classTopology (Simplicial.star T.complex)
  letI : LocallyConnectedSpace (Simplicial.Realization T.complex) :=
    T.equiv.symm.locallyConnectedSpace
  obtain ⟨f,hf⟩ := Flat.simplyConnectedCover_closedEmbedding V T.star hV T.star_isOpen
    hc T.stars_cover T.star_simplyConnected
  obtain ⟨m,g,hg⟩ := Simplicial.starClass_finiteTorus_embedding T.complex
  letI := Flat.classTopology (fun j => T.equiv ⁻¹' Simplicial.star T.complex j)
  let e := Flat.homeoClassEquiv (Simplicial.star T.complex) T.equiv
  have he : IsClosedEmbedding e.symm :=
    (Flat.homeoClassHomeomorph (Simplicial.star T.complex) T.equiv).symm.isClosedEmbedding
  exact ⟨m, g.comp (e.symm.toMonoidHom.comp f), hg.comp (he.comp hf)⟩

end
end Ueda.Topology
