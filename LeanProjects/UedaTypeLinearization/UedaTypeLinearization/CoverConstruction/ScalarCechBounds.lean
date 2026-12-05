module

public import UedaTypeLinearization.CoverConstruction.CompactFlatParallel
public import UedaTypeLinearization.CoverConstruction.ScalarFunctionRealization

/-! Function-valued Cech estimates feed the actual sheaf-valued solver,
with no change of constants. The analytic estimate itself is an explicit
unproved input, not registered as classical background. -/

@[expose] public section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

def FunctionCechPrimitive (C : Set X) (V : J → Set X) (τ : J → J → X → ℂ)
    (g : J → J → X → ℂ) (a : J → X → ℂ) : Prop :=
  (∀ j, LocallyHolomorphicOnSubset 𝓘(ℂ, E) (C ∩ V j) (a j)) ∧
    ∀ j k x, x ∈ C ∩ V j → x ∈ C ∩ V k → τ j k x * a k x - a j x = g j k x

def FunctionCechEstimate (C : Set X) (V : J → Set X) (τ : J → J → X → ℂ) (K : ℝ) : Prop :=
  ∀ (g : J → J → X → ℂ) (B : ℝ), 0 ≤ B →
    (∀ j k x, x ∈ C ∩ V j → x ∈ C ∩ V k → ‖g j k x‖ ≤ B) →
    (∃ a, FunctionCechPrimitive (E := E) C V τ g a) →
    ∃ a, FunctionCechPrimitive (E := E) C V τ g a ∧
      ∀ j x, x ∈ C ∩ V j → ‖a j x‖ ≤ K * B

namespace TwistedGraded
theorem coefficient_functions_surjective {C : Set X}
    (D : GradedGerm.Generator (E := E) C) (q : ℕ) (U : Opens C) (hU : U ≤ D.region)
    (a : X → ℂ) (ha : LocallyHolomorphicOnSubset 𝓘(ℂ, E) (ambientCenterRegion C U) a) :
    ∃ s : Section (E := E) C q U,
      EqOn (fun x => RankOne.scalarCoefficient q (polynomialCoordinates D q U hU s x)) a
        (ambientCenterRegion C U) := by
  let c := Conormal.scalarSectionOfFunction C U a ha
  refine ⟨(coefficientEquiv D q U hU).symm c, ?_⟩
  intro x hx
  change RankOne.scalarCoefficient q (Transverse.homogeneousPolynomial q
    (Conormal.scalarFunction C U ((coefficientEquiv D q U hU)
      ((coefficientEquiv D q U hU).symm c)) x)) = a x
  rw [LinearEquiv.apply_symm_apply, RankOne.scalarCoefficient_monomial]
  exact Conormal.scalarSectionOfFunction_spec C U a ha hx
end TwistedGraded

namespace RankOne
variable {C : Set X} {V : J → Set X} {hV : ∀ j, IsOpen (V j)}
  {S : SectionSheaf C} {T : J → J → X → Matrix.unitaryGroup (Fin 1) ℂ} {q : ℕ}
  (F : PolynomialFrameSheaf 𝓘(ℂ, E) C V hV S T q)

def FunctionRealization : Prop :=
  ∀ j a, LocallyHolomorphicOnSubset 𝓘(ℂ, E) (C ∩ V j) a →
    ∃ s : S.Section (centerOpen C (V j) (hV j)),
      EqOn (fun x => scalarCoefficient q (F.toSectionCharts.coordinates j s x)) a (C ∩ V j)

theorem function_primitive_of_section
    (g : CechOne S (fun j => centerOpen C (V j) (hV j)))
    (b : CechZero S (fun j => centerOpen C (V j) (hV j)))
    (hb : IsCechPrimitive S (fun j => centerOpen C (V j) (hV j)) g b) :
    FunctionCechPrimitive (E := E) C V (fun j k x => phase (T j k x) q)
      (oneCoordinate F g) (zeroCoordinate F b) :=
  ⟨fun j => F.toSectionCharts.holomorphic j (b j) 0 (Finsupp.single 0 q),
    (primitive_scalar_iff F g b).mp hb⟩

theorem section_primitive_of_function (hreal : FunctionRealization F)
    (g : CechOne S (fun j => centerOpen C (V j) (hV j))) (a : J → X → ℂ)
    (ha : FunctionCechPrimitive (E := E) C V (fun j k x => phase (T j k x) q)
      (oneCoordinate F g) a) :
    ∃ b, IsCechPrimitive S (fun j => centerOpen C (V j) (hV j)) g b ∧
      ∀ j, EqOn (zeroCoordinate F b j) (a j) (C ∩ V j) := by
  choose b hb using fun j => hreal j (a j) (ha.1 j)
  refine ⟨b, (primitive_scalar_iff F g b).mpr ?_, hb⟩
  intro j k x hxj hxk
  rw [show zeroCoordinate F b k x = a k x from hb k hxk,
    show zeroCoordinate F b j x = a j x from hb j hxj]
  exact ha.2 j k x hxj hxk

theorem coboundary_iff_function (hreal : FunctionRealization F)
    (g : CechOne S (fun j => centerOpen C (V j) (hV j))) :
    CechCoboundary S (fun j => centerOpen C (V j) (hV j)) g ↔
      ∃ a, FunctionCechPrimitive (E := E) C V (fun j k x => phase (T j k x) q)
        (oneCoordinate F g) a := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨_, function_primitive_of_section F g b hb⟩
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb, _⟩ := section_primitive_of_function F hreal g a ha
    exact ⟨b, hb⟩

theorem bounded_primitive_of_function_estimate (hreal : FunctionRealization F) (K : ℝ)
    (hestimate : FunctionCechEstimate (E := E) C V (fun j k x => phase (T j k x) q) K) :
    ∀ g B, 0 ≤ B → F.toOverlapCoordinates.Bounded (fun j => C ∩ V j) g B →
      CechCoboundary S (fun j => centerOpen C (V j) (hV j)) g →
      ∃ b, IsCechPrimitive S (fun j => centerOpen C (V j) (hV j)) g b ∧
        F.toSectionCharts.Bounded b (K * B) := by
  intro g B hB hg hc
  obtain ⟨a, ha, hn⟩ := hestimate (oneCoordinate F g) B hB ((one_bound_iff F g B).mp hg)
    ((coboundary_iff_function F hreal g).mp hc)
  obtain ⟨b, hb, he⟩ := section_primitive_of_function F hreal g a ha
  refine ⟨b, hb, (zero_bound_iff F b _).mpr ?_⟩
  intro j x hx
  rw [he j hx]
  exact hn j x hx

end RankOne

/-- Two solutions of the same Cech equation differ by an actual global
section. This controls the normalization ambiguity used in estimates. -/
theorem primitive_difference_global {Y L : Type} [TopologicalSpace Y]
    (S : SectionSheaf Y) (U : L → Opens Y) (hcover : ∀ x : Y, ∃ j, x ∈ U j)
    (g : CechOne S U) (a b : CechZero S U)
    (ha : IsCechPrimitive S U g a) (hb : IsCechPrimitive S U g b) :
    ∃ σ : S.Section ⊤, ∀ j, S.restrict le_top σ = a j - b j := by
  apply S.glue U (fun _ => le_top) (fun x _ => hcover x) (fun j => a j - b j)
  intro j k
  have he := (ha j k (U j ⊓ U k) inf_le_left inf_le_right).trans
    (hb j k (U j ⊓ U k) inf_le_left inf_le_right).symm
  rw [map_sub, map_sub]
  exact (sub_eq_sub_iff_sub_eq_sub.mp he).symm

namespace RankOne
variable {Y L : Type} [TopologicalSpace Y] [ChartedSpace (ℂ × ℂ) Y]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y] [T2Space Y]
  {C : Set Y} {V : L → Set Y} {hV : ∀ j, IsOpen (V j)}
  {S : SectionSheaf C} {T : L → L → Y → Matrix.unitaryGroup (Fin 1) ℂ} {q : ℕ}
  (F : PolynomialFrameSheaf 𝓘(ℂ, ℂ × ℂ) C V hV S T q)

theorem primitive_difference_parallel
    (hmax : Background.CompactReducedNormRigidity Y)
    (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (hcover : C ⊆ ⋃ j, V j)
    (g : CechOne S (fun j => centerOpen C (V j) (hV j)))
    (a b : CechZero S (fun j => centerOpen C (V j) (hV j)))
    (ha : IsCechPrimitive S (fun j => centerOpen C (V j) (hV j)) g a)
    (hb : IsCechPrimitive S (fun j => centerOpen C (V j) (hV j)) g b) :
    ∀ j, IsLocallyConstant (fun x : ↥(C ∩ V j) =>
      zeroCoordinate F a j x - zeroCoordinate F b j x) := by
  obtain ⟨σ, hσ⟩ := primitive_difference_global S (fun j => centerOpen C (V j) (hV j))
    (fun x => by
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover x.property)
      exact ⟨j, hj⟩) g a b ha hb
  intro j
  have he : (fun x : ↥(C ∩ V j) => zeroCoordinate F a j x - zeroCoordinate F b j x) =
      (fun x : ↥(C ∩ V j) => globalScalar F σ j x) := by
    funext x
    change scalarCoefficient q (F.coordinates j _ le_rfl (a j) x) -
      scalarCoefficient q (F.coordinates j _ le_rfl (b j) x) =
        scalarCoefficient q (F.coordinates j _ le_rfl (S.restrict le_top σ) x)
    rw [hσ j, map_sub, Pi.sub_apply, map_sub]
  rw [he]
  exact globalScalar_locallyConstant F hmax hC hcompact hcover σ j

end RankOne

end
end Ueda
