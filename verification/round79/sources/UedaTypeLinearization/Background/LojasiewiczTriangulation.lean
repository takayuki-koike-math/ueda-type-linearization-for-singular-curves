module
public import UedaTypeLinearization.Background.FiniteTriangulationStars
public import UedaTypeLinearization.Background.NormalizedCurvePathTopology

/-! The compact-analytic-curve specialization of Lojasiewicz's
triangulation theorem, followed by proved finite-complex consequences.
Reference: Lojasiewicz (1964), section 3, Theorem 2, printed p.464;
ANNS III.2.55 and Remark III.2.56. Compactness turns a compatible locally
finite triangulation of the closed analytic subset into a finite one.
We state this compact specialization, not the full relative theorem for
all locally finite families of semianalytic subsets. -/
@[expose] public section
open Set Topology
open scoped Manifold ContDiff
namespace Ueda.Topology
noncomputable section
variable {X : Type} [TopologicalSpace X] (T : FiniteTriangulation X)

def FiniteTriangulation.star (i : Fin T.vertices) : Set X :=
  T.equiv ⁻¹' Simplicial.star T.complex i

theorem FiniteTriangulation.star_isOpen (i : Fin T.vertices) : IsOpen (T.star i) :=
  (Simplicial.star_isOpen T.complex i).preimage T.equiv.continuous

theorem FiniteTriangulation.stars_cover (x : X) : ∃ i, x ∈ T.star i :=
  Simplicial.stars_cover T.complex (T.equiv x)

def FiniteTriangulation.intersection (s : Finset (Fin T.vertices)) : Set X :=
  T.equiv ⁻¹' Simplicial.starIntersection T.complex s

def FiniteTriangulation.intersectionHomeomorph (s : Finset (Fin T.vertices)) :
    T.intersection s ≃ₜ Simplicial.starIntersection T.complex s where
  toFun x := ⟨T.equiv x.val, x.property⟩
  invFun y := ⟨T.equiv.symm y.val, by simpa [FiniteTriangulation.intersection] using y.property⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem FiniteTriangulation.intersection_contractible {s : Finset (Fin T.vertices)}
    (hs : s ∈ T.complex.faces) : ContractibleSpace (T.intersection s) := by
  letI := Simplicial.starIntersection_contractible T.complex hs
  exact (T.intersectionHomeomorph s).contractibleSpace

theorem FiniteTriangulation.star_contractible (i : Fin T.vertices) :
    ContractibleSpace (T.star i) := by
  have he : T.star i = T.intersection {i} := by
    ext x; simp [FiniteTriangulation.star, FiniteTriangulation.intersection,
      Simplicial.star, Simplicial.starIntersection]
  rw [he]
  exact T.intersection_contractible (T.complex.singleton_mem i)

theorem FiniteTriangulation.star_simplyConnected (i : Fin T.vertices) :
    SimplyConnectedSpace (T.star i) := by
  letI := T.star_contractible i
  infer_instance

theorem FiniteTriangulation.star_locallyPathConnected [LocallyPathConnectedSpace X]
    (i : Fin T.vertices) : LocallyPathConnectedSpace (T.star i) :=
  (T.star_isOpen i).locallyPathConnectedSpace

theorem FiniteTriangulation.simplicialH1_finitely_generated :
    AddGroup.FG (Simplicial.H1 T.complex) :=
  Simplicial.h1_finitely_generated T.complex

end
end Ueda.Topology

namespace Ueda.Background
/-- Explicit external triangulation theorem in the compact-curve form.
It contains only a finite complex and a homeomorphism. -/
def LojasiewiczCompactCurveTriangulation : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
    (C : Set X), Geometry.ReducedAnalyticCurve C → IsCompact C →
      Nonempty (Ueda.Topology.FiniteTriangulation C)

theorem triangulated_simplicialH1_finitely_generated
    (hL : LojasiewiczCompactCurveTriangulation)
    (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcomp : IsCompact C) :
    ∃ T : Ueda.Topology.FiniteTriangulation C, AddGroup.FG (Simplicial.H1 T.complex) := by
  obtain ⟨T⟩ := hL X C hC hcomp
  exact ⟨T, T.simplicialH1_finitely_generated⟩
end Ueda.Background
