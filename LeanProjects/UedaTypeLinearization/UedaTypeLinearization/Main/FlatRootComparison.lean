module

public import UedaTypeLinearization.GeometricPreparedEntry
public import UedaTypeLinearization.Main.GeneratorComparison
public import UedaTypeLinearization.Main.ScalarLocallyConstantTransitions

/-! The holomorphic comparison between arbitrary local roots and the
prescribed conormal frames is locally constant on the compact reduced
centre. Finite normalizing neighborhoods are constructed, not assumed. -/

@[expose] public section
open Set Filter
open scoped Topology Manifold ContDiff
namespace Ueda.Main
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {X J K A : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  (P : PreparedCover (ℂ × ℂ) X J (Fin 1)) {Ω : Set X} {f : X → ℂ} {m : ℕ}
  (B : RootAtlas (ℂ × ℂ) X K P.Z Ω f m)
  (L : CommonUnitRefinement P.scalarDefiningCover B.toScalarDefiningCover A)

theorem CommonUnitRefinement.coefficient_value_compatibility
    (hthin : interior P.Z = ∅) (i k : A) (x : X)
    (hx : x ∈ P.Z ∩ (L.domain i ∩ L.domain k)) :
    L.coefficient i x *
      P.T (L.source i) (L.source k)
        ⟨x, hx.1, L.in_source i hx.2.1, L.in_source k hx.2.2⟩ 0 0 =
      B.transition (L.target i) (L.target k) x * L.coefficient k x := by
  let p : StalkOverlapPoints P.Z L.domain i k := ⟨x, hx⟩
  have h := congrArg (Conormal.pointValue (E := ℂ × ℂ) P.Z ⟨x, hx.1⟩)
    (L.prepared_conormal_compatibility P B hthin i k p)
  change holomorphicValue 𝓘(ℂ, ℂ × ℂ) x (by simp)
    (L.coefficientGerm i x hx.2.1 * holomorphicConstant 𝓘(ℂ, ℂ × ℂ) {x}
      (P.T (L.source i) (L.source k) (L.sourceOverlapPoint i k p) 0 0)) =
    holomorphicValue 𝓘(ℂ, ℂ × ℂ) x (by simp)
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) {x} (B.transition (L.target i) (L.target k) x) *
        L.coefficientGerm k x hx.2.2) at h
  rw [map_mul, map_mul] at h
  have hc (a : A) (ha : x ∈ L.domain a) :
      holomorphicValue 𝓘(ℂ, ℂ × ℂ) x (by simp) (L.coefficientGerm a x ha) =
        L.coefficient a x :=
    holomorphicValue_representative _ _ (L.coefficient a) rfl x (by simp)
  have ht (z : ℂ) : holomorphicValue 𝓘(ℂ, ℂ × ℂ) x (by simp)
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) {x} z) = z :=
    holomorphicValue_representative _ _ (fun _ => z) rfl x (by simp)
  rw [hc i hx.2.1, hc k hx.2.2, ht, ht] at h
  exact h

theorem CommonUnitRefinement.coefficient_norm_compatible
    (hthin : interior P.Z = ∅) (i k : A) (x : X)
    (hi : x ∈ P.Z ∩ L.domain i) (hk : x ∈ P.Z ∩ L.domain k) :
    ‖L.coefficient i x‖ = ‖L.coefficient k x‖ := by
  have h := congrArg norm (L.coefficient_value_compatibility P B hthin i k x
    ⟨hi.1, hi.2, hk.2⟩)
  rw [norm_mul, norm_mul, B.unit_norm _ _ x ⟨L.in_target i hi.2, L.in_target k hk.2⟩,
    one_mul] at h
  let p : StalkOverlapPoints P.Z P.V (L.source i) (L.source k) :=
    ⟨x, hi.1, L.in_source i hi.2, L.in_source k hk.2⟩
  have hunit : ‖P.T (L.source i) (L.source k) p 0 0‖ = 1 := by
    rw [← P.hTunit]
    exact unitary_scalar_norm_one _
  rw [hunit, mul_one] at h
  exact h

theorem CommonUnitRefinement.coefficient_locallyConstant
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve P.Z) (hthin : interior P.Z = ∅) :
    ∀ i, IsLocallyConstant (fun x : ↥(P.Z ∩ L.domain i) => L.coefficient i x) := by
  apply hmax P.Z hC P.hZ A L.domain L.isOpen L.covers L.coefficient
  · intro i x hx
    exact ⟨L.domain i, L.isOpen i, hx.2, L.coefficient i, L.holomorphic i, fun _ _ => rfl⟩
  · exact L.coefficient_norm_compatible P B hthin

/-- The coefficient is constant on the centre trace of each new domain.
The ambient holomorphic coefficient itself need not be constant. -/
structure ConstantUnitRefinement (R : Type) where
  index : R → A
  domain : R → Set X
  isOpen : ∀ r, IsOpen (domain r)
  subordinate : ∀ r, domain r ⊆ L.domain (index r)
  covers : P.Z ⊆ ⋃ r, domain r
  constant : R → ℂ
  nonzero : ∀ r, constant r ≠ 0
  on_center : ∀ r x, x ∈ P.Z ∩ domain r → L.coefficient (index r) x = constant r

theorem CommonUnitRefinement.exists_constantUnitRefinement
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve P.Z) (hthin : interior P.Z = ∅) :
    ∃ s : Finset P.Z, Nonempty (ConstantUnitRefinement P B L ↥s) := by
  classical
  have hlocal : ∀ x : P.Z, ∃ (i : A) (W : Set X) (c : ℂ),
      IsOpen W ∧ x.val ∈ W ∧ W ⊆ L.domain i ∧ c ≠ 0 ∧
        ∀ y, y ∈ P.Z ∩ W → L.coefficient i y = c := by
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (L.covers x.property)
    have hlc := L.coefficient_locallyConstant P B hmax hC hthin i
    obtain ⟨W, hW, hpre⟩ := isOpen_induced_iff.mp (hlc.isOpen_fiber (L.coefficient i x))
    have hxW : x.val ∈ W := by
      have hh : (⟨x.val, x.property, hi⟩ : ↥(P.Z ∩ L.domain i)) ∈
          {y : ↥(P.Z ∩ L.domain i) | L.coefficient i y = L.coefficient i x} := rfl
      rw [← hpre] at hh
      exact hh
    refine ⟨i, W ∩ L.domain i, L.coefficient i x,
      hW.inter (L.isOpen i), ⟨hxW, hi⟩, inter_subset_right, L.nonzero i x hi, ?_⟩
    intro y hy
    have hh : (⟨y, hy.1, hy.2.2⟩ : ↥(P.Z ∩ L.domain i)) ∈
        (Subtype.val : ↥(P.Z ∩ L.domain i) → X) ⁻¹' W := hy.2.1
    rw [hpre] at hh
    exact hh
  choose i W c hW hpW hsub hc hconst using hlocal
  have hcover : P.Z ⊆ ⋃ x : P.Z, W x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, hpW ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := P.hZ.elim_finite_subcover W hW hcover
  refine ⟨s, ⟨{
    index := fun r => i r.val
    domain := fun r => W r.val
    isOpen := fun r => hW r.val
    subordinate := fun r => hsub r.val
    covers := ?_
    constant := fun r => c r.val
    nonzero := fun r => hc r.val
    on_center := fun r => hconst r.val
  }⟩⟩
  intro x hx
  obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.mp (hs hx)
  exact mem_iUnion.mpr ⟨⟨y, hys⟩, hxy⟩

end
end Ueda.Main
