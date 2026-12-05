module

public import UedaTypeLinearization.NormalizedCechAssembly

/-! A nowhere-vanishing holomorphic trivialization of a unitary cocycle
gives an actual locally constant unitary gauge on a compact reduced curve.
This proves the injectivity needed for holomorphic versus flat triviality;
it does not silently identify a cover-dependent quotient with all Pic(C). -/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda.Flat
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {X J : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  (C : Set X) (V : J → Set X)

theorem locallyHolomorphic_of_locallyConstant (W : Set X) (a : X → ℂ)
    (ha : IsLocallyConstant (fun x : W => a x)) :
    LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) W a := by
  intro x hx
  obtain ⟨B, hB, hpre⟩ := isOpen_induced_iff.mp (ha.isOpen_fiber (a x))
  have hBx : x ∈ B := by
    have hh : (⟨x, hx⟩ : W) ∈ {y : W | a y = a x} := rfl
    rw [← hpre] at hh
    exact hh
  refine ⟨B, hB, hBx, fun _ => a x, contMDiffOn_const, ?_⟩
  intro y hy
  have hh : (⟨y, hy.1⟩ : W) ∈ (Subtype.val : W → X) ⁻¹' B := hy.2
  rw [hpre] at hh
  exact hh.symm

/-- The values of a trivializing holomorphic morphism on the local frames:
when e_j = t_jk e_k, its coefficients satisfy a_j = t_jk a_k.
Equivalently, their reciprocals are coefficients of a nowhere-zero section. -/
structure HolomorphicTrivialization
    (t : Cocycle (fun j => (Subtype.val : C → X) ⁻¹' V j)) where
  coefficient : J → X → ℂ
  holomorphic : ∀ j, LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) (C ∩ V j) (coefficient j)
  nonzero : ∀ j x, x ∈ C ∩ V j → coefficient j x ≠ 0
  equation : ∀ j k x (hj : x ∈ C ∩ V j) (hk : x ∈ C ∩ V k),
    coefficient j x = (t.val j k ⟨⟨x, hj.1⟩, hj.2, hk.2⟩ : ℂ) * coefficient k x

variable {C V} {t : Cocycle (fun j => (Subtype.val : C → X) ⁻¹' V j)}
namespace HolomorphicTrivialization
variable (H : HolomorphicTrivialization C V t)

theorem norm_compatible (j k : J) (x : X)
    (hj : x ∈ C ∩ V j) (hk : x ∈ C ∩ V k) :
    ‖H.coefficient j x‖ = ‖H.coefficient k x‖ := by
  rw [H.equation j k x hj hk, norm_mul, Circle.norm_coe, one_mul]

theorem locally_constant (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (hV : ∀ j, IsOpen (V j)) (hcover : C ⊆ ⋃ j, V j) :
    ∀ j, IsLocallyConstant (fun x : ↥(C ∩ V j) => H.coefficient j x) :=
  hmax C hC hcompact J V hV hcover H.coefficient H.holomorphic H.norm_compatible

def unitValue (j : J) (x : ↥((Subtype.val : C → X) ⁻¹' V j)) : Circle :=
  ⟨H.coefficient j x.val.val / (‖H.coefficient j x.val.val‖ : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr (H.nonzero j x.val.val ⟨x.val.property, x.property⟩))⟩

def unitGauge (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (hV : ∀ j, IsOpen (V j)) (hcover : C ⊆ ⋃ j, V j) :
    Cochain (fun j => (Subtype.val : C → X) ⁻¹' V j) := fun j =>
  ⟨H.unitValue j, by
    apply IsLocallyConstant.desc _ ((↑) : Circle → ℂ) _ Circle.coe_injective
    have hl := (H.locally_constant hmax hC hcompact hV hcover j).comp
      (fun z : ℂ => z / (‖z‖ : ℂ))
    exact hl.comp_continuous ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk
      (fun x => ⟨x.val.property, x.property⟩))⟩

theorem unitGauge_coboundary (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (hV : ∀ j, IsOpen (V j)) (hcover : C ⊆ ⋃ j, V j) :
    coboundary _ (H.unitGauge hmax hC hcompact hV hcover) = t := by
  apply Subtype.ext
  funext j k
  apply LocallyConstant.ext
  intro x
  apply Circle.ext
  change (H.coefficient j x.val.val / (‖H.coefficient j x.val.val‖ : ℂ)) /
    (H.coefficient k x.val.val / (‖H.coefficient k x.val.val‖ : ℂ)) = (t.val j k x : ℂ)
  have hj : x.val.val ∈ C ∩ V j := ⟨x.val.property, x.property.1⟩
  have hk : x.val.val ∈ C ∩ V k := ⟨x.val.property, x.property.2⟩
  rw [H.norm_compatible j k x.val.val hj hk]
  have hn : (‖H.coefficient k x.val.val‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (H.nonzero k _ hk))
  have he := H.equation j k x.val.val hj hk
  apply (div_eq_iff (div_ne_zero (H.nonzero k _ hk) hn)).mpr
  rw [he]
  ring

include H in
theorem class_eq_one (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (hV : ∀ j, IsOpen (V j)) (hcover : C ⊆ ⋃ j, V j) : classOf _ t = 1 :=
  (classOf_eq_one_iff _ t).mpr
    ⟨H.unitGauge hmax hC hcompact hV hcover,
      H.unitGauge_coboundary hmax hC hcompact hV hcover⟩

end HolomorphicTrivialization

def Cochain.ambientCoefficient
    (u : Cochain (fun j => (Subtype.val : C → X) ⁻¹' V j)) (j : J) (x : X) : ℂ := by
  classical
  exact if h : x ∈ C ∩ V j then (u j ⟨⟨x, h.1⟩, h.2⟩ : ℂ) else 1

theorem Cochain.ambientCoefficient_on
    (u : Cochain (fun j => (Subtype.val : C → X) ⁻¹' V j)) (j : J) (x : X)
    (hx : x ∈ C ∩ V j) :
    u.ambientCoefficient j x = (u j ⟨⟨x, hx.1⟩, hx.2⟩ : ℂ) := dif_pos hx

def Cochain.holomorphicTrivialization
    (u : Cochain (fun j => (Subtype.val : C → X) ⁻¹' V j)) :
    HolomorphicTrivialization C V (coboundary _ u) where
  coefficient := u.ambientCoefficient
  holomorphic j := by
    apply locallyHolomorphic_of_locallyConstant
    have hl := ((u j).isLocallyConstant.comp ((↑) : Circle → ℂ)).comp_continuous
      ((continuous_subtypeVal.subtype_mk (fun x : ↥(C ∩ V j) => x.property.1)).subtype_mk
        (fun x => x.property.2))
    have he : (fun x : ↥(C ∩ V j) => u.ambientCoefficient j x) =
        (fun x : ↥(C ∩ V j) => (u j ⟨⟨x.val, x.property.1⟩, x.property.2⟩ : ℂ)) := by
      funext x
      exact u.ambientCoefficient_on j x x.property
    rw [he]
    exact hl
  nonzero j x hx := by
    rw [u.ambientCoefficient_on j x hx]
    exact Circle.coe_ne_zero _
  equation j k x hj hk := by
    rw [u.ambientCoefficient_on j x hj, u.ambientCoefficient_on k x hk]
    change (u j _ : ℂ) = ((u j _ / u k _ : Circle) : ℂ) * (u k _ : ℂ)
    rw [Circle.coe_div, div_mul_cancel₀ _ (Circle.coe_ne_zero _)]

theorem class_eq_one_iff_holomorphic_trivialization
    (t : Cocycle (fun j => (Subtype.val : C → X) ⁻¹' V j))
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (hV : ∀ j, IsOpen (V j)) (hcover : C ⊆ ⋃ j, V j) :
    classOf _ t = 1 ↔ Nonempty (HolomorphicTrivialization C V t) := by
  constructor
  · intro h
    obtain ⟨u, rfl⟩ := (classOf_eq_one_iff _ t).mp h
    exact ⟨u.holomorphicTrivialization⟩
  · rintro ⟨H⟩
    exact H.class_eq_one hmax hC hcompact hV hcover

theorem torsion_of_holomorphic_trivialization
    (t : Cocycle (fun j => (Subtype.val : C → X) ⁻¹' V j)) (m : ℕ)
    (H : HolomorphicTrivialization C V (t ^ m))
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (hV : ∀ j, IsOpen (V j)) (hcover : C ⊆ ⋃ j, V j) : classOf _ t ^ m = 1 := by
  rw [← map_pow]
  exact H.class_eq_one hmax hC hcompact hV hcover

theorem class_eq_of_holomorphic_comparison
    (s t : Cocycle (fun j => (Subtype.val : C → X) ⁻¹' V j))
    (H : HolomorphicTrivialization C V (s / t))
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (hV : ∀ j, IsOpen (V j)) (hcover : C ⊆ ⋃ j, V j) : classOf _ s = classOf _ t := by
  apply div_eq_one.mp
  rw [← map_div]
  exact H.class_eq_one hmax hC hcompact hV hcover

end
end Ueda.Flat
