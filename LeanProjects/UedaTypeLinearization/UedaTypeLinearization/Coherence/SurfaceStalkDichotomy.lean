module
public import UedaTypeLinearization.Oka.RadicalIdealDichotomy
public import UedaTypeLinearization.Coherence.NonisolatedPlaneZeros

/-! The point/principal-ideal dichotomy for the actual surface stalks,
and the exclusion of the point case for a single analytic zero equation. -/
@[expose] public section
open Set Filter
open scoped Topology Manifold ContDiff
namespace Ueda.Oka
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

theorem surface_stalk_principal_or_maximal (C : Set X) (p : X) :
    (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p).IsPrincipal ∨
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p =
        IsLocalRing.maximalIdeal (HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({p} : Set X)) := by
  let R := HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({p} : Set X)
  let e := analyticPlaneSurfaceEquiv Background.planeHolomorphicAnalytic_proved p
  letI : NoZeroDivisors R := by
    refine { eq_zero_or_eq_zero_of_mul_eq_zero := ?_ }
    intro a b hab
    have h : e.symm a * e.symm b = 0 := by rw [← map_mul, hab, map_zero]
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (e.symm.injective (by simpa only [map_zero] using h))
    · exact Or.inr (e.symm.injective (by simpa only [map_zero] using h))
  letI : IsDomain R := NoZeroDivisors.to_isDomain R
  letI := Background.surfacePointNoetherian_unconditional X p
  letI := Background.surfacePoint_uniqueFactorization_unconditional X p
  exact radical_ideal_principal_or_maximal
    (Background.surfacePointKrullDimensionTwo_unconditional X p)
    _ (centerStalkIdeal_isRadical C p)

theorem maximal_stalk_isolated (C : Set X) (p : X)
    (hmax : centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p =
      IsLocalRing.maximalIdeal (HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({p} : Set X))) :
    ∀ᶠ q in 𝓝 p, q ∈ C → q = p := by
  let e := Extension.centeredSurfaceChart p
  have hep : e p = 0 := Extension.centeredSurfaceChart_center p
  have hp : p ∈ e.source := Extension.centeredSurfaceChart_center_mem_source p
  have hz (f : ℂ × ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0) :
      ∀ᶠ q in 𝓝 p, q ∈ C → f (e q) = 0 := by
    let a := centeredChartAnalyticGerm p f hf
    have ha : a ∈ centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p := by
      rw [hmax]
      change ¬ IsUnit a
      intro hu
      have h := (hu.map (holomorphicValue 𝓘(ℂ, ℂ × ℂ) p (mem_singleton p))).ne_zero
      change f (e p) ≠ 0 at h
      exact h (hep ▸ hf0)
    have h := (mem_centerStalkIdeal_representative 𝓘(ℂ, ℂ × ℂ) C p a
      (fun q => f (e q)) rfl).mp ha
    simpa only [nhdsWithin, eventually_inf_principal] using h
  filter_upwards [hz Prod.fst analyticAt_fst rfl, hz Prod.snd analyticAt_snd rfl,
    e.open_source.mem_nhds hp] with q hq1 hq2 hqe hqC
  apply e.injOn hqe hp
  exact (Prod.ext (hq1 hqC) (hq2 hqC)).trans hep.symm

theorem stalk_principal_of_hypersurface (C : Set X) (p : X) (hpC : p ∈ C)
    (V : Set X) (hV : IsOpen V) (hpV : p ∈ V) (f : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f V)
    (hz : ∀ q ∈ V, f q = 0 ↔ q ∈ C) :
    (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p).IsPrincipal := by
  rcases surface_stalk_principal_or_maximal C p with h | h
  · exact h
  obtain ⟨T, hTsub, hT, hpT⟩ := mem_nhds_iff.mp (maximal_stalk_isolated C p h)
  let W := V ∩ T
  have hW : IsOpen W := hV.inter hT
  have hpW : p ∈ W := ⟨hpV, hpT⟩
  let Ω := Extension.surfaceChartDomain p W
  let e := Extension.centeredSurfaceChart p
  let s := Extension.surfaceEquationInChart p f
  have hΩ : IsOpen Ω := Extension.isOpen_surfaceChartDomain p hW
  have h0Ω : (0 : ℂ × ℂ) ∈ Ω := Extension.zero_mem_surfaceChartDomain p hpW
  have hs : AnalyticOnNhd ℂ s Ω := Geometry.analytic_surfaceEquation
    Background.planeHolomorphicAnalytic_proved p W hW f (hf.mono inter_subset_left)
  have hs0 : s 0 = 0 := by
    change f (e.symm 0) = 0
    rw [Extension.centeredSurfaceChart_inverse_zero]
    exact (hz p hpV).mpr hpC
  obtain ⟨z, hzΩ, hz0, hsz⟩ := exists_nonzero_plane_zero Ω hΩ h0Ω s hs hs0
  have heqp : e.symm z = p := hTsub hzΩ.2.2 ((hz _ hzΩ.2.1).mp hsz)
  have he0 : e p = 0 := Extension.centeredSurfaceChart_center p
  exact (hz0 (by rw [← e.right_inv hzΩ.1, heqp, he0])).elim

end
end Ueda.Oka
