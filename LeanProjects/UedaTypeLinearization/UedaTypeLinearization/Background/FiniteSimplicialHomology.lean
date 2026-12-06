module
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Int.Basic

/-! The actual degree-one cycle/boundary quotient of a finite simplicial
complex. Its finite generation is proved by Noetherianity of Z, rather
than included in a triangulation premise. Comparison with the singular
homology of a realized space is a separate theorem. -/
@[expose] public section
open Set
namespace Ueda.Simplicial
noncomputable section
variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

abbrev Edge := {e : Fin n × Fin n // {e.1, e.2} ∈ K.faces}
abbrev Triangle := {t : Fin n × Fin n × Fin n // {t.1, t.2.1, t.2.2} ∈ K.faces}
abbrev ZeroChains := Fin n →₀ ℤ
abbrev OneChains := Edge K →₀ ℤ
abbrev TwoChains := Triangle K →₀ ℤ

def boundaryOne : OneChains K →ₗ[ℤ] ZeroChains (n := n) :=
  Finsupp.linearCombination ℤ (fun e =>
    Finsupp.single e.val.2 1 - Finsupp.single e.val.1 1)

def edge01 (t : Triangle K) : Edge K :=
  ⟨(t.val.1, t.val.2.1), (K.isRelLowerSet_faces t.property).2
    (by simp [Finset.subset_iff]) (by simp)⟩
def edge02 (t : Triangle K) : Edge K :=
  ⟨(t.val.1, t.val.2.2), (K.isRelLowerSet_faces t.property).2
    (by simp [Finset.subset_iff]) (by simp)⟩
def edge12 (t : Triangle K) : Edge K :=
  ⟨(t.val.2.1, t.val.2.2), (K.isRelLowerSet_faces t.property).2
    (by simp [Finset.subset_iff]) (by simp)⟩

def boundaryTwo : TwoChains K →ₗ[ℤ] OneChains K :=
  Finsupp.linearCombination ℤ (fun t =>
    Finsupp.single (edge12 K t) 1 - Finsupp.single (edge02 K t) 1 +
      Finsupp.single (edge01 K t) 1)

theorem boundary_comp_boundary : (boundaryOne K).comp (boundaryTwo K) = 0 := by
  ext t
  simp [boundaryOne, boundaryTwo, edge01, edge02, edge12]

abbrev Cycles := LinearMap.ker (boundaryOne K)

def boundaryToCycles : TwoChains K →ₗ[ℤ] Cycles K :=
  (boundaryTwo K).codRestrict (Cycles K) (fun c => by
    change boundaryOne K (boundaryTwo K c) = 0
    exact DFunLike.congr_fun (boundary_comp_boundary K) c)

abbrev Boundaries := LinearMap.range (boundaryToCycles K)

/-- First simplicial homology, presented as cycles modulo boundaries. -/
abbrev H1 := Cycles K ⧸ Boundaries K

instance cycles_finite : Module.Finite ℤ (Cycles K) := by
  classical
  letI : Fintype (Edge K) := Fintype.ofFinite _
  letI : Module.Finite ℤ (OneChains K) := inferInstance
  infer_instance
instance h1_finite : Module.Finite ℤ (H1 K) := inferInstance

theorem h1_finitely_generated : AddGroup.FG (H1 K) :=
  Module.Finite.iff_addGroup_fg.mp inferInstance

end
end Ueda.Simplicial
