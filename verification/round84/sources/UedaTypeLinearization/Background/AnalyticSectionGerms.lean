module
public import UedaTypeLinearization.Background.AnalyticIdealSections
public import UedaTypeLinearization.Background.CoherentIdealLocalGeneration

/-! Ring maps from actual analytic sections to the existing holomorphic
germ ring, and comparison of the ideal sheaf with the full vanishing ideal. -/
@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff
namespace Ueda.AnalyticSheaf
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

def sectionGerm (D : Opens X) (U : Opens D) (p : U) :
    Section (E := ℂ × ℂ) D univ U →+* HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p.val : X)} : Set X) where
  toFun s := Main.scalarPointGerm (E := ℂ × ℂ) (ambientOpen D U : Set X) (ambientOpen D U).isOpen
    (functionOfSection D U s) (functionOfSection_holomorphic D U s) (p.val : X) ⟨p.val, p.property, rfl⟩
  map_one' := by
    apply Subtype.ext; apply Germ.coe_eq.mpr
    change ∀ᶠ x in 𝓝ˢ ({(p.val : X)} : Set X), functionOfSection D U 1 x = 1
    rw [nhdsSet_singleton]
    filter_upwards [(ambientOpen D U).isOpen.mem_nhds ⟨p.val, p.property, rfl⟩] with x hx
    obtain ⟨q, hq, rfl⟩ := hx
    rw [functionOfSection_at D U 1 ⟨q, hq⟩]; rfl
  map_mul' s t := by
    apply Subtype.ext; apply Germ.coe_eq.mpr
    change ∀ᶠ x in 𝓝ˢ ({(p.val : X)} : Set X),
      functionOfSection D U (s * t) x = functionOfSection D U s x * functionOfSection D U t x
    rw [nhdsSet_singleton]
    filter_upwards [(ambientOpen D U).isOpen.mem_nhds ⟨p.val, p.property, rfl⟩] with x hx
    obtain ⟨q, hq, rfl⟩ := hx
    simp only [functionOfSection_at D U _ ⟨q, hq⟩]; rfl
  map_zero' := by
    apply Subtype.ext; apply Germ.coe_eq.mpr
    change ∀ᶠ x in 𝓝ˢ ({(p.val : X)} : Set X), functionOfSection D U 0 x = 0
    rw [nhdsSet_singleton]
    filter_upwards [(ambientOpen D U).isOpen.mem_nhds ⟨p.val, p.property, rfl⟩] with x hx
    obtain ⟨q, hq, rfl⟩ := hx
    rw [functionOfSection_at D U 0 ⟨q, hq⟩]; rfl
  map_add' s t := by
    apply Subtype.ext; apply Germ.coe_eq.mpr
    change ∀ᶠ x in 𝓝ˢ ({(p.val : X)} : Set X),
      functionOfSection D U (s + t) x = functionOfSection D U s x + functionOfSection D U t x
    rw [nhdsSet_singleton]
    filter_upwards [(ambientOpen D U).isOpen.mem_nhds ⟨p.val, p.property, rfl⟩] with x hx
    obtain ⟨q, hq, rfl⟩ := hx
    simp only [functionOfSection_at D U _ ⟨q, hq⟩]; rfl

theorem sectionGerm_res (D : Opens X) {U V : Opens D} (h : V ≤ U)
    (p : V) (s : Section (E := ℂ × ℂ) D univ U) :
    sectionGerm D V p (restriction D univ (homOfLE h) s) =
      sectionGerm D U ⟨p.val, h p.property⟩ s := by
  apply Subtype.ext; apply Germ.coe_eq.mpr
  change ∀ᶠ x in 𝓝ˢ ({(p.val : X)} : Set X),
    functionOfSection D V (restriction D univ (homOfLE h) s) x = functionOfSection D U s x
  rw [nhdsSet_singleton]
  filter_upwards [(ambientOpen D V).isOpen.mem_nhds ⟨p.val, p.property, rfl⟩] with x hx
  obtain ⟨q, hq, rfl⟩ := hx
  rw [functionOfSection_at D V _ ⟨q, hq⟩, functionOfSection_at D U s ⟨q, h hq⟩]
  rfl

theorem idealSection_germ_mem (D : Opens X) (Z : Set D) (U : Opens D) (p : U)
    (s : IdealSection (E := ℂ × ℂ) D Z U) :
    sectionGerm D U p (idealInclusion D Z U s) ∈
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) (ambientSubset D Z) (p.val : X) := by
  apply scalarPointGerm_mem_center_of_vanishing_anywhere (ambientSubset D Z)
    (ambientOpen D U) (ambientOpen D U).isOpen (functionOfSection D U (idealInclusion D Z U s))
    (functionOfSection_holomorphic D U (idealInclusion D Z U s)) _ (p.val : X)
    ⟨p.val, p.property, rfl⟩
  rintro q ⟨⟨z, hz, rfl⟩, hq⟩
  have hzU : z ∈ U := (mem_ambientOpen D U z).mp hq
  rw [functionOfSection_at D U _ ⟨z, hzU⟩]
  exact (restriction_eq_zero_iff D Z U _).mp (idealInclusion_vanishes D Z U s) ⟨z, hzU⟩ hz

theorem exists_idealSection_germ (D : Opens X) (Z : Set D) (p : D)
    (a : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X))
    (ha : a ∈ centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) (ambientSubset D Z) (p : X)) :
    ∃ (U : Opens D) (hpU : p ∈ U) (s : IdealSection (E := ℂ × ℂ) D Z U),
      sectionGerm D U ⟨p, hpU⟩ (idealInclusion D Z U s) = a := by
  obtain ⟨f, hf, hhol⟩ := a.property
  have hz := (mem_centerStalkIdeal_representative 𝓘(ℂ, ℂ × ℂ)
    (ambientSubset D Z) (p : X) a f hf).mp ha
  have hz' : ∀ᶠ q in 𝓝 (p : X), q ∈ ambientSubset D Z → f q = 0 := by
    simpa only [nhdsWithin, eventually_inf_principal] using hz
  have hh : ∀ᶠ q in 𝓝 (p : X), ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f q := by
    simpa only [nhdsSet_singleton] using hhol
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp (hh.and hz')
  let U := centerOpen (D : Set X) V hV
  have hfU : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f (ambientOpen D U) := by
    rintro q ⟨z, hz, rfl⟩
    exact (hVsub hz).1.contMDiffWithinAt
  let t := sectionOfFunction D U f hfU
  have ht : toSubset D Z U t = 0 := by
    apply (restriction_eq_zero_iff D Z U t).mpr
    intro z hz
    exact (hVsub z.property).2 ⟨z.val, hz, rfl⟩
  obtain ⟨s, hs⟩ := exists_idealSection D Z U t ht
  refine ⟨U, hpV, s, ?_⟩
  rw [hs]
  apply Subtype.ext
  change (functionOfSection D U t : Germ (𝓝ˢ ({(p : X)} : Set X)) ℂ) = a.val
  rw [← hf]
  apply Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [(ambientOpen D U).isOpen.mem_nhds ⟨p, hpV, rfl⟩] with x hx
  obtain ⟨q, hq, rfl⟩ := hx
  rw [functionOfSection_at D U t ⟨q, hq⟩]
  rfl

theorem germ_of_span_mem (D : Opens X) (Z : Set D) (U : Opens D) (p : U)
    {I : Type} (s : I → IdealSection (E := ℂ × ℂ) D Z U)
    (J : Ideal (HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p.val : X)} : Set X)))
    (hs : ∀ i, sectionGerm D U p (idealInclusion D Z U (s i)) ∈ J)
    (t : IdealSection (E := ℂ × ℂ) D Z U)
    (ht : t ∈ Submodule.span (Section (E := ℂ × ℂ) D univ U) (Set.range s)) :
    sectionGerm D U p (idealInclusion D Z U t) ∈ J := by
  induction ht using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hs i
  | zero => simpa using J.zero_mem
  | add x y hx hy ihx ihy => simpa using J.add_mem ihx ihy
  | smul r x hx ih =>
      rw [map_smul]
      change sectionGerm D U p (r * idealInclusion D Z U x) ∈ J
      rw [map_mul]
      exact J.mul_mem_left _ ih

end
end Ueda.AnalyticSheaf
