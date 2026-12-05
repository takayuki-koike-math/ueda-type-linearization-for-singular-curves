module

public import UedaTypeLinearization.FormalCartierAssembly

/-! Finite local defining systems in the language of the manuscript.
Their transitions are locally constant functions on the full ambient
overlap. Neither a prescribed frame normalization nor a common power
function is part of the input. -/

@[expose] public section
open Set Filter
open scoped Topology Manifold ContDiff
namespace Ueda.Main
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

structure FlatDefiningSystem (E X J : Type)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    (C Ω : Set X) extends ScalarDefiningCover E X J C Ω where
  transition : J → J → X → ℂ
  locally_constant : ∀ j k,
    IsLocallyConstant (fun x : ↥(domain j ∩ domain k) => transition j k x)
  unit_norm : ∀ j k x, x ∈ domain j ∩ domain k → ‖transition j k x‖ = 1
  equation : ∀ j k x, x ∈ domain j ∩ domain k →
    coord j x = transition j k x * coord k x
  diagonal : ∀ j x, x ∈ domain j → transition j j x = 1
  cocycle : ∀ j k l x, x ∈ (domain j ∩ domain k) ∩ domain l →
    transition j k x * transition k l x = transition j l x

structure RootUnityDefiningSystem (E X J : Type)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    (C Ω : Set X) (m : ℕ) extends FlatDefiningSystem E X J C Ω where
  roots : ∀ j k x, x ∈ domain j ∩ domain k → transition j k x ^ m = 1

def HasFiniteFlatDefiningSystem (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] (C : Set X) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (Ω : Set X), Nonempty (FlatDefiningSystem E X K C Ω)

def HasFiniteRootUnityDefiningSystem (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] (C : Set X) (m : ℕ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (Ω : Set X), Nonempty (RootUnityDefiningSystem E X K C Ω m)

variable {C Ω : Set X} {f : X → ℂ} {m : ℕ}

def RootAtlas.toRootUnitySystem (B : RootAtlas E X J C Ω f m) :
    RootUnityDefiningSystem E X J C Ω m where
  toScalarDefiningCover := B.toScalarDefiningCover
  transition := B.transition
  locally_constant := B.locally_constant
  unit_norm := B.unit_norm
  equation := B.equation
  diagonal := B.diagonal
  cocycle := B.cocycle
  roots := B.roots

namespace RootUnityDefiningSystem
variable (B : RootUnityDefiningSystem E X J C Ω m)

def powerFunction (x : X) : ℂ := by
  classical
  exact if h : ∃ j, x ∈ B.domain j then B.coord (Classical.choose h) x ^ m else 0

theorem powerFunction_on (j : J) (x : X) (hx : x ∈ B.domain j) :
    B.powerFunction x = B.coord j x ^ m := by
  classical
  have h : ∃ j, x ∈ B.domain j := ⟨j, hx⟩
  rw [powerFunction, dif_pos h]
  have he := B.equation (Classical.choose h) j x ⟨Classical.choose_spec h, hx⟩
  rw [he, mul_pow, B.roots _ _ x ⟨Classical.choose_spec h, hx⟩, one_mul]

/-- The common power function is an output of gluing the local powers. -/
def toRootAtlas : RootAtlas E X J C Ω B.powerFunction m where
  toScalarDefiningCover := B.toScalarDefiningCover
  power_eq j x hx := (B.powerFunction_on j x hx).symm
  transition := B.transition
  locally_constant := B.locally_constant
  roots := B.roots
  unit_norm := B.unit_norm
  equation := B.equation
  diagonal := B.diagonal
  cocycle := B.cocycle

end RootUnityDefiningSystem

/-- An interface adapter for the previously proved unitary comparison.
At order zero the two power fields are identities z^0=1. No positive
torsion condition or root-of-unity conclusion is inferred from this
adapter; the comparison theorem uses only the flat defining system. -/
private def flatComparisonAdapter (B : FlatDefiningSystem E X J C Ω) :
    RootAtlas E X J C Ω (fun _ => 1) 0 where
  toScalarDefiningCover := B.toScalarDefiningCover
  power_eq _ _ _ := pow_zero _
  transition := B.transition
  locally_constant := B.locally_constant
  roots _ _ _ _ := pow_zero _
  unit_norm := B.unit_norm
  equation := B.equation
  diagonal := B.diagonal
  cocycle := B.cocycle

section Surface
variable {X J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {P : PreparedCover (ℂ × ℂ) X J (Fin 1)}

def LinearizedSystem.toFlatDefiningSystem (L : LinearizedSystem P) :
    FlatDefiningSystem (ℂ × ℂ) X J P.Z (⋃ j, L.domain j) where
  ambient_isOpen := isOpen_iUnion L.isOpen
  domain := L.domain
  isOpen := L.isOpen
  subordinate j _ hx := mem_iUnion.mpr ⟨j, hx⟩
  covers := L.covers
  coord := L.scalar
  holomorphic := L.scalar_holomorphic
  zero_iff := L.scalar_zero_iff
  generates := Formal.linearized_scalar_generates L
  transition := L.scalarTransition
  locally_constant := L.scalarTransition_locally_constant
  unit_norm := L.scalarTransition_norm_one
  equation := L.scalarTransition_equation
  diagonal := L.scalarTransition_diagonal
  cocycle := L.scalarTransition_cocycle

theorem LinearizedSystem.hasFiniteFlatDefiningSystem (L : LinearizedSystem P) :
    HasFiniteFlatDefiningSystem (ℂ × ℂ) X P.Z :=
  ⟨J, inferInstance, ⋃ j, L.domain j, ⟨L.toFlatDefiningSystem⟩⟩

theorem PreparedCover.infiniteType_of_flatDefiningSystem
    (P : PreparedCover (ℂ × ℂ) X J (Fin 1)) {Ω : Set X}
    (B : FlatDefiningSystem (ℂ × ℂ) X K P.Z Ω)
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve P.Z) (hthin : interior P.Z = ∅)
    (hadmissible : ∀ W, P.admissible W) : P.InfiniteType :=
  P.infiniteType_of_rootAtlas (flatComparisonAdapter B) hmax hC hthin hadmissible

theorem PreparedCover.infiniteType_of_finiteFlatDefiningSystem
    (P : PreparedCover (ℂ × ℂ) X J (Fin 1))
    (H : HasFiniteFlatDefiningSystem (ℂ × ℂ) X P.Z)
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve P.Z) (hthin : interior P.Z = ∅)
    (hadmissible : ∀ W, P.admissible W) : P.InfiniteType := by
  obtain ⟨K, _, Ω, ⟨B⟩⟩ := H
  exact P.infiniteType_of_flatDefiningSystem B hmax hC hthin hadmissible

theorem PreparedCover.finiteRootUnity_iff_finiteRootAtlas
    (P : PreparedCover (ℂ × ℂ) X J (Fin 1)) (m : ℕ) :
    HasFiniteRootUnityDefiningSystem (ℂ × ℂ) X P.Z m ↔ P.HasFiniteRootAtlas m := by
  constructor
  · rintro ⟨K, hK, Ω, ⟨B⟩⟩
    exact ⟨K, hK, Ω, B.powerFunction, ⟨B.toRootAtlas⟩⟩
  · rintro ⟨K, hK, Ω, f, ⟨B⟩⟩
    exact ⟨K, hK, Ω, ⟨B.toRootUnitySystem⟩⟩

theorem PreparedCover.infiniteType_iff_finiteFlat_of_linearization
    (P : PreparedCover (ℂ × ℂ) X J (Fin 1))
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve P.Z) (hthin : interior P.Z = ∅)
    (hadmissible : ∀ W, P.admissible W)
    (hlinear : P.InfiniteType ↔ Nonempty (LinearizedSystem P)) :
    P.InfiniteType ↔ HasFiniteFlatDefiningSystem (ℂ × ℂ) X P.Z := by
  constructor
  · intro H
    obtain ⟨L⟩ := hlinear.mp H
    exact L.hasFiniteFlatDefiningSystem
  · intro H
    exact P.infiniteType_of_finiteFlatDefiningSystem H hmax hC hthin hadmissible

end Surface
end
end Ueda.Main
