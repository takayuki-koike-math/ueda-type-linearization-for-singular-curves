module

public import UedaTypeLinearization.Main.MainTheorems

/-!
# Scalar U(1)-valued transition functions on full ambient overlaps

The author's 2026-12-04 correction to Theorems 1.1 and 1.2 specifies locally
constant U(1)-valued functions on V_j ∩ V_k, rather than one constant per
overlap. The existing LinearizedSystem already has exactly the required
ambient local constancy. Here it is extracted explicitly in rank one.
No connectedness of an overlap, and no replacement flat structure, is used.
-/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda.Main
noncomputable section

/-- The complex unit circle, written as the exact norm-one subtype. -/
abbrev UnitCircleValue := {z : ℂ // ‖z‖ = 1}

theorem unitary_scalar_norm_one (U : Matrix.unitaryGroup (Fin 1) ℂ) :
    ‖U.val 0 0‖ = 1 := by
  have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0)
    (Matrix.UnitaryGroup.star_mul_self U)
  have hmul : star (U.val 0 0) * U.val 0 0 = 1 := by
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply] using h
  have hn := congrArg norm hmul
  simp only [norm_mul, norm_star, norm_one] at hn
  nlinarith [norm_nonneg (U.val 0 0)]

variable {E X J : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [Fintype J]
  {P : PreparedCover E X J (Fin 1)}

namespace LinearizedSystem

variable (L : LinearizedSystem P)

def scalarTransition (j k : J) (x : X) : ℂ := L.transition j k x 0 0

theorem scalarTransition_locally_constant (j k : J) :
    IsLocallyConstant (fun x : ↥(L.domain j ∩ L.domain k) => L.scalarTransition j k x) :=
  (L.locally_constant j k).comp (fun M => M 0 0)

theorem scalarTransition_norm_one (j k : J) (x : X) (hx : x ∈ L.domain j ∩ L.domain k) :
    ‖L.scalarTransition j k x‖ = 1 := by
  obtain ⟨U, hU⟩ := L.unitary j k x hx
  change ‖L.transition j k x 0 0‖ = 1
  rw [← hU]
  exact unitary_scalar_norm_one U

/-- Defined on the actual whole overlap, including all its components. -/
def circleTransition (j k : J) : ↥(L.domain j ∩ L.domain k) → UnitCircleValue :=
  fun x => ⟨L.scalarTransition j k x, L.scalarTransition_norm_one j k x x.property⟩

theorem circleTransition_locally_constant (j k : J) :
    IsLocallyConstant (L.circleTransition j k) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro p
  obtain ⟨W, hW, hpW, heq⟩ := (IsLocallyConstant.iff_exists_open _).mp
    (L.scalarTransition_locally_constant j k) p
  exact ⟨W, hW, hpW, fun q hq => Subtype.ext (heq q hq)⟩

theorem scalarTransition_equation (j k : J) (x : X) (hx : x ∈ L.domain j ∩ L.domain k) :
    L.coord j x 0 = L.scalarTransition j k x * L.coord k x 0 := by
  simpa only [scalar, scalarTransition] using L.scalar_equation j k x hx

theorem circle_equation (j k : J) (x : ↥(L.domain j ∩ L.domain k)) :
    L.coord j x 0 = (L.circleTransition j k x : ℂ) * L.coord k x 0 :=
  L.scalarTransition_equation j k x x.property

theorem scalarTransition_diagonal (j : J) (x : X) (hx : x ∈ L.domain j) :
    L.scalarTransition j j x = 1 := by
  change L.transition j j x 0 0 = 1
  rw [L.diagonal j x hx]
  simp

theorem scalarTransition_cocycle (j k l : J) (x : X)
    (hx : x ∈ L.domain j ∩ L.domain k ∩ L.domain l) :
    L.scalarTransition j k x * L.scalarTransition k l x = L.scalarTransition j l x := by
  have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) (L.cocycle j k l x hx)
  simpa only [scalarTransition, Matrix.mul_apply, Fin.sum_univ_one] using h

theorem scalar_matches_prescribed (j k : J) (p : StalkOverlapPoints P.Z P.V j k)
    (hp : (p : X) ∈ L.domain j ∩ L.domain k) :
    L.scalarTransition j k p = P.T j k p 0 0 :=
  congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) (L.matches_center j k p hp)

/-- The finite-order assertion is pointwise on the whole ambient overlap. -/
theorem circle_root_property (m : ℕ) (hroot : L.RootTransitions m)
    (j k : J) (x : ↥(L.domain j ∩ L.domain k)) :
    (L.circleTransition j k x : ℂ) ^ m = 1 := hroot j k x x.property

/-- The same conclusion type is available for both existing relative
endpoints, without imposing global constancy on disconnected overlaps. -/
theorem scalar_transition_functions :
    ∃ t : ∀ j k, ↥(L.domain j ∩ L.domain k) → UnitCircleValue,
      (∀ j k, IsLocallyConstant (t j k)) ∧
      (∀ j k (x : ↥(L.domain j ∩ L.domain k)),
        L.coord j x 0 = (t j k x : ℂ) * L.coord k x 0) :=
  ⟨L.circleTransition, L.circleTransition_locally_constant, L.circle_equation⟩

end LinearizedSystem
end
end Ueda.Main
