module

public import UedaTypeLinearization.Main.TransitionShrinking
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Powers of rank-one linearizing coordinates

Source status: NOT compiled in this session.

This file implements the gluing and multiplicity part of the forward
implication of Proposition 3.11. It constructs an actual holomorphic
function, not just a formal symbol. The principal point ideal is the m-th
power of the center ideal. Properness, surjectivity onto a disc, the
converse local-root construction, and comparison of flat structures are
NOT asserted here.
-/

open scoped Topology Manifold ContDiff BigOperators
open Set TopologicalSpace Filter

namespace Ueda.Main

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Gluing

variable {X J : Type*}

/-- Set-theoretic gluing of compatible scalar functions. The extension by
zero outside the union is irrelevant to holomorphicity on the union. -/
public theorem exists_glued_scalar_function
    (V : J → Set X) (f : J → X → ℂ)
    (hglue : ∀ j k x, x ∈ V j ∩ V k → f j x = f k x) :
    ∃ F : X → ℂ, ∀ j x, x ∈ V j → F x = f j x := by
  classical
  let F : X → ℂ := fun x =>
    if hx : ∃ j, x ∈ V j then f (Classical.choose hx) x else 0
  refine ⟨F, ?_⟩
  intro j x hx
  have hex : ∃ k, x ∈ V k := ⟨j, hx⟩
  dsimp [F]
  rw [dif_pos hex]
  exact hglue (Classical.choose hex) j x ⟨Classical.choose_spec hex, hx⟩

/-- No branch of a root is needed in this direction: roots-of-unity
transition equations imply equality of powers algebraically. -/
public theorem powers_agree_on_overlaps
    (V : J → Set X) (u : J → X → ℂ) (t : J → J → X → ℂ) (m : ℕ)
    (heq : ∀ j k x, x ∈ V j ∩ V k → u j x = t j k x * u k x)
    (hroot : ∀ j k x, x ∈ V j ∩ V k → t j k x ^ m = 1) :
    ∀ j k x, x ∈ V j ∩ V k → u j x ^ m = u k x ^ m := by
  intro j k x hx
  rw [heq j k x hx, mul_pow, hroot j k x hx, one_mul]

end Gluing

section ScalarManifold

variable {E X J : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- Holomorphicity is local on an open cover; this also verifies that the
arbitrary extension off the union in `exists_glued_scalar_function` causes
no difficulty. -/
public theorem contMDiffOn_of_local_scalar_equalities
    (V : J → Set X) (hV : ∀ j, IsOpen (V j)) (f : J → X → ℂ)
    (hf : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (f j) (V j))
    (F : X → ℂ) (hlocal : ∀ j x, x ∈ V j → F x = f j x) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ F (⋃ j, V j) := by
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  have hfj := (hf j).contMDiffAt ((hV j).mem_nhds hj)
  apply (hfj.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(hV j).mem_nhds hj] with y hy
  exact hlocal j y hy

/-- The scalar germ of an actual holomorphic function at a point of its
open domain. This uses the inherited actual holomorphic point ring. -/
@[expose] public def scalarPointGerm
    (V : Set X) (hV : IsOpen V) (f : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f V) (p : X) (hp : p ∈ V) :
    HolomorphicAlong 𝓘(ℂ, E) ({p} : Set X) :=
  HolomorphicAlong.ofFun 𝓘(ℂ, E) f
    (contMDiffOn_holomorphic_near_set ({p} : Set X) V hV
      (singleton_subset_iff.mpr hp) f hf)

@[simp] public theorem scalarPointGerm_val
    (V : Set X) (hV : IsOpen V) (f : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f V) (p : X) (hp : p ∈ V) :
    (scalarPointGerm V hV f hf p hp).val =
      (f : Germ (𝓝ˢ ({p} : Set X)) ℂ) := rfl

end ScalarManifold

variable {E X J : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [Fintype J]

/-- The scalar coordinate of a rank-one realized system. -/
@[expose] public def LinearizedSystem.scalar
    {P : PreparedCover E X J (Fin 1)} (L : LinearizedSystem P) (j : J) (x : X) : ℂ :=
  L.coord j x 0

/-- The matrix equation in rank one is the usual scalar transition equation. -/
public theorem LinearizedSystem.scalar_equation
    {P : PreparedCover E X J (Fin 1)} (L : LinearizedSystem P)
    (j k : J) (x : X) (hx : x ∈ L.domain j ∩ L.domain k) :
    L.scalar j x = L.transition j k x 0 0 * L.scalar k x := by
  have h := congrFun (L.equation j k x hx) (0 : Fin 1)
  simpa [LinearizedSystem.scalar, Matrix.mulVec, dotProduct] using h

public theorem LinearizedSystem.scalar_holomorphic
    {P : PreparedCover E X J (Fin 1)} (L : LinearizedSystem P) (j : J) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (L.scalar j) (L.domain j) :=
  (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).contMDiff.comp_contMDiffOn (L.holomorphic j)

public theorem LinearizedSystem.scalar_zero_iff
    {P : PreparedCover E X J (Fin 1)} (L : LinearizedSystem P)
    (j : J) (x : X) (hx : x ∈ L.domain j) :
    L.scalar j x = 0 ↔ x ∈ P.Z := by
  have hscalar : L.scalar j x = 0 ↔ L.coord j x = 0 := by
    constructor
    · intro h
      ext i
      change L.coord j x i = (0 : ℂ)
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      simpa only [hi, LinearizedSystem.scalar] using h
    · intro h
      simp [LinearizedSystem.scalar, h]
  exact hscalar.trans (L.zero_iff j x hx)

/-- A property on the actual ambient overlaps, stronger than a property
specified only for the center transitions. It can be obtained by the
shrinking theorem in `TransitionShrinking`. -/
@[expose] public def LinearizedSystem.RootTransitions
    {P : PreparedCover E X J (Fin 1)} (L : LinearizedSystem P) (m : ℕ) : Prop :=
  ∀ j k x, x ∈ L.domain j ∩ L.domain k → (L.transition j k x 0 0) ^ m = 1

/-- A genuine holomorphic power function, with its local equations and
zero fiber. This does NOT include properness or a surjectivity assertion. -/
public structure PowerFunction
    {P : PreparedCover E X J (Fin 1)} (L : LinearizedSystem P) (m : ℕ) where
  toFun : X → ℂ
  holomorphic : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ toFun (⋃ j, L.domain j)
  local_eq : ∀ j x, x ∈ L.domain j → toFun x = L.scalar j x ^ m
  zero_iff : ∀ x, x ∈ ⋃ j, L.domain j → (toFun x = 0 ↔ x ∈ P.Z)

/-- The forward power-gluing construction, with no proper-map theorem
assumed as a parameter. -/
public theorem LinearizedSystem.exists_powerFunction
    {P : PreparedCover E X J (Fin 1)} (L : LinearizedSystem P)
    (m : ℕ) (hm : 0 < m) (hroot : L.RootTransitions m) :
    Nonempty (PowerFunction L m) := by
  obtain ⟨F, hF⟩ := exists_glued_scalar_function L.domain
    (fun j x => L.scalar j x ^ m)
    (powers_agree_on_overlaps L.domain L.scalar
      (fun j k x => L.transition j k x 0 0) m L.scalar_equation hroot)
  have hhol : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ F (⋃ j, L.domain j) :=
    contMDiffOn_of_local_scalar_equalities L.domain L.isOpen
      (fun j x => L.scalar j x ^ m) (fun j => (L.scalar_holomorphic j).pow m) F hF
  refine ⟨⟨F, hhol, hF, ?_⟩⟩
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  rw [hF j x hj]
  constructor
  · intro hz
    apply (L.scalar_zero_iff j x hj).mp
    by_contra hne
    exact (pow_ne_zero m hne) hz
  · intro hz
    rw [(L.scalar_zero_iff j x hj).mpr hz, zero_pow (Nat.ne_of_gt hm)]

/-- A power function's point germ is the m-th power of the corresponding
coordinate germ, not merely a function with the same zero set. -/
public theorem PowerFunction.pointGerm_eq_pow
    {P : PreparedCover E X J (Fin 1)} {L : LinearizedSystem P} {m : ℕ}
    (F : PowerFunction L m) (j : J) (p : X) (hp : p ∈ L.domain j) :
    scalarPointGerm (⋃ a, L.domain a) (isOpen_iUnion L.isOpen)
        F.toFun F.holomorphic p (mem_iUnion.mpr ⟨j, hp⟩) =
      manifoldPointCoordinates (L.domain j) (L.isOpen j) (L.coord j)
        (L.holomorphic j) p hp 0 ^ m := by
  apply Subtype.ext
  change (scalarPointGerm _ _ _ _ _ _).val =
    (holomorphicAlongSubring 𝓘(ℂ, E) ({p} : Set X)).subtype
      (manifoldPointCoordinates (L.domain j) (L.isOpen j) (L.coord j)
        (L.holomorphic j) p hp 0 ^ m)
  rw [map_pow, scalarPointGerm_val]
  -- Normalize the subring inclusion to the value projection used by the lemma.
  change (F.toFun : Germ (𝓝ˢ ({p} : Set X)) ℂ) =
    (manifoldPointCoordinates (L.domain j) (L.isOpen j) (L.coord j)
      (L.holomorphic j) p hp 0).val ^ m
  rw [manifoldPointCoordinates_val]
  change (F.toFun : Germ (𝓝ˢ ({p} : Set X)) ℂ) =
    (Germ.coeRingHom (R := ℂ) (𝓝ˢ ({p} : Set X))
      (fun x => L.coord j x 0)) ^ m
  rw [← map_pow]
  apply Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [(L.isOpen j).mem_nhds hp] with x hx
  exact F.local_eq j x hx

/-- The local ideal multiplicity required for the divisor equation:
(F)_p = I_{C,p}^m. Constructing the divisor itself, and proving the proper
map statement, remain outside this theorem. -/
public theorem PowerFunction.principalIdeal_eq_center_pow
    {P : PreparedCover E X J (Fin 1)} {L : LinearizedSystem P} {m : ℕ}
    (F : PowerFunction L m) (j : J) (p : X) (hp : p ∈ P.Z ∩ L.domain j) :
    Ideal.span {(scalarPointGerm (⋃ a, L.domain a) (isOpen_iUnion L.isOpen)
      F.toFun F.holomorphic p (mem_iUnion.mpr ⟨j, hp.2⟩))} =
        centerStalkIdeal 𝓘(ℂ, E) P.Z p ^ m := by
  let u := manifoldPointCoordinates (L.domain j) (L.isOpen j) (L.coord j)
    (L.holomorphic j) p hp.2
  have hrange : Set.range u = {u 0} := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      simp only [hi, mem_singleton_iff]
    · intro hz
      exact ⟨0, (mem_singleton_iff.mp hz).symm⟩
  have hgen : Ideal.span {u 0} = centerStalkIdeal 𝓘(ℂ, E) P.Z p := by
    rw [← hrange]
    exact (L.frame j p hp).1
  rw [F.pointGerm_eq_pow j p hp.2, ← Ideal.span_singleton_pow, hgen]

end

end Ueda.Main
