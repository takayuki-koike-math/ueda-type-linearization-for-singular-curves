module

public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-!
# Shrinking around a compact zero fibre

Source status: NOT COMPILED. Written against the pinned mathlib source.

This is the topological step in the forward direction of Proposition 3.11.
Properness is proved from compactness and a boundary-avoidance argument; it
is not an input. The local image-neighbourhood hypothesis used in this file
is discharged using holomorphicity in `HolomorphicOpen` and `ProperPowerMap`.
The arbitrary values of a function outside its open domain are never used.
-/

open scoped Topology
open Set Filter Metric

namespace Ueda.Main

noncomputable section

set_option maxHeartbeats 800000

/-- Restriction of an ambient function to an open disc, with both source
and target represented by their actual topological subtypes. -/
@[expose] public def restrictToDisc {X : Type*} (f : X → ℂ)
    (U : Set X) (r : ℝ) (h : MapsTo f U (ball 0 r)) :
    U → ball (0 : ℂ) r :=
  fun x => ⟨f x, h x.property⟩

@[simp] public theorem restrictToDisc_val {X : Type*} (f : X → ℂ)
    (U : Set X) (r : ℝ) (h : MapsTo f U (ball 0 r)) (x : U) :
    (restrictToDisc f U r h x : ℂ) = f x := rfl

/-- Output of the shrinking construction, not an assumed proper-map
principle. `proper` uses mathlib's filter-theoretic `IsProperMap`. -/
public structure ProperDiscRestriction {X : Type*} [TopologicalSpace X]
    (f : X → ℂ) (Ω Z : Set X) where
  radius : ℝ
  radius_pos : 0 < radius
  domain : Set X
  isOpen : IsOpen domain
  contains : Z ⊆ domain
  subordinate : domain ⊆ Ω
  mapsTo : MapsTo f domain (ball 0 radius)
  proper : IsProperMap (restrictToDisc f domain radius mapsTo)
  surjective : Function.Surjective (restrictToDisc f domain radius mapsTo)

section Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Compact inverse images on a fixed compact container only require
continuity on the container, not an artificial global extension. -/
public theorem isCompact_inter_preimage_of_continuousOn
    {K : Set X} (hK : IsCompact K) {f : X → ℂ} (hf : ContinuousOn f K)
    {C : Set ℂ} (hC : IsClosed C) : IsCompact (K ∩ f ⁻¹' C) :=
  hK.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hK.isClosed hC)
    inter_subset_left

/-- When the inverse image of the disc in a compact container does not
meet its boundary, the restriction is proper. Compactness is checked in
the *source subtype*; compactness of its ambient image alone is not silently
substituted for it. -/
public theorem isProperMap_restrictToDisc_of_compact_container
    {f : X → ℂ} {K U : Set X} {r : ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K)
    (hU : U = K ∩ f ⁻¹' ball 0 r) (hmaps : MapsTo f U (ball 0 r)) :
    IsProperMap (restrictToDisc f U r hmaps) := by
  let g := restrictToDisc f U r hmaps
  have hUK : U ⊆ K := by rw [hU]; exact inter_subset_left
  have hg : Continuous g := by
    exact (hf.mono hUK).domRestrict.subtype_mk (fun x => hmaps x.property)
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hg, ?_⟩
  intro A hA
  let C : Set ℂ := Subtype.val '' A
  have hC : IsCompact C := hA.image continuous_subtypeVal
  have hpre : IsCompact (K ∩ f ⁻¹' C) :=
    isCompact_inter_preimage_of_continuousOn hK hf hC.isClosed
  apply Subtype.isCompact_iff.mpr
  have heq : (Subtype.val '' (g ⁻¹' A) : Set X) = K ∩ f ⁻¹' C := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hUK y.property, ⟨g y, hy, rfl⟩⟩
    · rintro ⟨hxK, z, hzA, hzx⟩
      have hxr : f x ∈ ball (0 : ℂ) r := by
        rw [← hzx]
        exact z.property
      have hxU : x ∈ U := by rw [hU]; exact ⟨hxK, hxr⟩
      refine ⟨⟨x, hxU⟩, ?_, rfl⟩
      have he : g ⟨x, hxU⟩ = z := Subtype.ext hzx.symm
      change g ⟨x, hxU⟩ ∈ A
      rw [he]
      exact hzA
  rw [heq]
  exact hpre

variable [LocallyCompactSpace X]

/-- Shrink around a compact zero fibre. The only image hypothesis says
that images of neighbourhoods of the fibre contain a neighbourhood of
zero; it says nothing about properness. In the holomorphic application it
will be derived, rather than included among the final geometric inputs. -/
public theorem exists_properDiscRestriction_of_image_nhds
    (f : X → ℂ) (Ω Z : Set X) (hΩ : IsOpen Ω)
    (hf : ContinuousOn f Ω) (hZ : IsCompact Z) (hZΩ : Z ⊆ Ω)
    (hzero : ∀ x ∈ Ω, f x = 0 ↔ x ∈ Z)
    (himage : ∀ W : Set X, IsOpen W → Z ⊆ W → W ⊆ Ω →
      f '' W ∈ 𝓝 (0 : ℂ)) :
    Nonempty (ProperDiscRestriction f Ω Z) := by
  classical
  obtain ⟨K, hK, hZK, hKΩ⟩ := exists_compact_between hZ hΩ hZΩ
  have hcontK : ContinuousOn f K := hf.mono hKΩ
  let B : Set X := K \ interior K
  have hB : IsCompact B := hK.diff isOpen_interior
  have hBΩ : B ⊆ Ω := fun _ hx => hKΩ hx.1
  have himageB : IsCompact (f '' B) := hB.image_of_continuousOn (hf.mono hBΩ)
  have hnotzero : (0 : ℂ) ∉ f '' B := by
    rintro ⟨x, hx, hfx⟩
    exact hx.2 (hZK ((hzero x (hBΩ hx)).mp hfx))
  have havoid : (f '' B)ᶜ ∈ 𝓝 (0 : ℂ) :=
    himageB.isClosed.isOpen_compl.mem_nhds hnotzero
  have hlocal : f '' interior K ∈ 𝓝 (0 : ℂ) :=
    himage (interior K) isOpen_interior hZK (interior_subset.trans hKΩ)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem havoid hlocal)
  let U : Set X := interior K ∩ f ⁻¹' ball 0 r
  have hUopen : IsOpen U :=
    (hf.mono (interior_subset.trans hKΩ)).isOpen_inter_preimage
      isOpen_interior isOpen_ball
  have hZU : Z ⊆ U := by
    intro x hx
    refine ⟨hZK hx, ?_⟩
    change f x ∈ ball (0 : ℂ) r
    rw [(hzero x (hZΩ hx)).mpr hx]
    exact mem_ball_self hr
  have hUΩ : U ⊆ Ω := fun _ hx => hKΩ (interior_subset hx.1)
  have hmaps : MapsTo f U (ball 0 r) := fun _ hx => hx.2
  have hUeq : U = K ∩ f ⁻¹' ball 0 r := by
    ext x
    constructor
    · intro hx
      exact ⟨interior_subset hx.1, hx.2⟩
    · rintro ⟨hxK, hxr⟩
      refine ⟨?_, hxr⟩
      by_contra hxint
      have hbad : f x ∈ f '' B := ⟨x, ⟨hxK, hxint⟩, rfl⟩
      exact (hball hxr).1 hbad
  have hsurj : Function.Surjective (restrictToDisc f U r hmaps) := by
    intro z
    obtain ⟨x, hxK, hfx⟩ := (hball z.property).2
    have hxU : x ∈ U := by
      refine ⟨hxK, ?_⟩
      change f x ∈ ball (0 : ℂ) r
      rw [hfx]
      exact z.property
    exact ⟨⟨x, hxU⟩, Subtype.ext hfx⟩
  exact ⟨{
    radius := r
    radius_pos := hr
    domain := U
    isOpen := hUopen
    contains := hZU
    subordinate := hUΩ
    mapsTo := hmaps
    proper := isProperMap_restrictToDisc_of_compact_container hK hcontK hUeq hmaps
    surjective := hsurj
  }⟩

end Topology

/-- The explicit radial homeomorphism from a positive-radius complex disc
to the unit disc. It will transport properness as well as surjectivity. -/
@[expose] public def complexDiscScale (r : ℝ) (hr : 0 < r) :
    ball (0 : ℂ) r ≃ₜ ball (0 : ℂ) 1 := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
  have hrnorm : ‖(r : ℂ)‖ = r := by simp [Real.norm_eq_abs, abs_of_pos hr]
  have hforward : ∀ z : ball (0 : ℂ) r, (z : ℂ) / (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    intro z
    change dist ((z : ℂ) / (r : ℂ)) 0 < 1
    rw [dist_zero_right, norm_div, hrnorm]
    apply (div_lt_iff₀ hr).mpr
    simpa only [mem_ball, dist_zero_right, one_mul] using z.property
  have hback : ∀ z : ball (0 : ℂ) 1, (r : ℂ) * (z : ℂ) ∈ ball (0 : ℂ) r := by
    intro z
    change dist ((r : ℂ) * (z : ℂ)) 0 < r
    rw [dist_zero_right, norm_mul, hrnorm]
    have hz : ‖(z : ℂ)‖ < 1 := by simpa only [mem_ball, dist_zero_right] using z.property
    nlinarith
  exact {
    toFun := fun z => ⟨(z : ℂ) / (r : ℂ), hforward z⟩
    invFun := fun z => ⟨(r : ℂ) * (z : ℂ), hback z⟩
    left_inv := by
      intro z
      apply Subtype.ext
      change (r : ℂ) * ((z : ℂ) / (r : ℂ)) = (z : ℂ)
      field_simp [hrC]
    right_inv := by
      intro z
      apply Subtype.ext
      change ((r : ℂ) * (z : ℂ)) / (r : ℂ) = (z : ℂ)
      field_simp [hrC]
    continuous_toFun := (continuous_subtypeVal.div_const (r : ℂ)).subtype_mk hforward
    continuous_invFun := (continuous_const.mul continuous_subtypeVal).subtype_mk hback
  }

@[simp] public theorem complexDiscScale_val (r : ℝ) (hr : 0 < r)
    (z : ball (0 : ℂ) r) :
    (complexDiscScale r hr z : ℂ) = (z : ℂ) / (r : ℂ) := rfl

/-- The proper, surjective unit-disc map obtained by rescaling a proper
disc restriction. The definition is an actual function on the open source. -/
@[expose] public def ProperDiscRestriction.unitMap
    {X : Type*} [TopologicalSpace X] {f : X → ℂ} {Ω Z : Set X}
    (D : ProperDiscRestriction f Ω Z) : D.domain → ball (0 : ℂ) 1 :=
  complexDiscScale D.radius D.radius_pos ∘ restrictToDisc f D.domain D.radius D.mapsTo

@[simp] public theorem ProperDiscRestriction.unitMap_val
    {X : Type*} [TopologicalSpace X] {f : X → ℂ} {Ω Z : Set X}
    (D : ProperDiscRestriction f Ω Z) (x : D.domain) :
    (D.unitMap x : ℂ) = f x / (D.radius : ℂ) := rfl

public theorem ProperDiscRestriction.unitMap_proper
    {X : Type*} [TopologicalSpace X] {f : X → ℂ} {Ω Z : Set X}
    (D : ProperDiscRestriction f Ω Z) : IsProperMap D.unitMap :=
  (complexDiscScale D.radius D.radius_pos).isProperMap.comp D.proper

public theorem ProperDiscRestriction.unitMap_surjective
    {X : Type*} [TopologicalSpace X] {f : X → ℂ} {Ω Z : Set X}
    (D : ProperDiscRestriction f Ω Z) : Function.Surjective D.unitMap :=
  (complexDiscScale D.radius D.radius_pos).surjective.comp D.surjective

end

end Ueda.Main
