module
public import UedaTypeLinearization.Coherence.HypersurfaceCoherence
public import UedaTypeLinearization.Background.CartanBAnalyticExtension

/-! Cartan B applies to the proved coherent full hypersurface ideal.
The former independent Oka II input is not used. -/
@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff
namespace Ueda.AnalyticSheaf
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem hypersurface_restriction_surjective_of_cartanB
    (hB : Background.CartanTheoremB)
    (D : Opens (ℂ × ℂ)) (hD : IsStein D) (g : ℂ × ℂ → ℂ)
    (hg : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ g D) :
    Function.Surjective (toSubset (E := ℂ × ℂ) D {p | g p = 0} ⊤) := by
  let Z : Set D := {p | g p = 0}
  letI : Subsingleton ((restrictionComplex (E := ℂ × ℂ) D Z).X₁.H 1) :=
    hB D hD (idealSheaf D Z) (hypersurface_ideal_coherent D g hg) 1 (by decide)
  exact Ueda.Cartan.sections_surjective_of_H1_zero (restrictionComplex_shortExact D Z)
    (isTerminalTop (α := Opens D))

theorem hypersurface_extension_of_cartanB
    (hB : Background.CartanTheoremB)
    (D : Opens (ℂ × ℂ)) (hD : IsStein D) (g : ℂ × ℂ → ℂ)
    (hg : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ g D)
    (f : ℂ × ℂ → ℂ)
    (hf : LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) (ambientSubset D {p | g p = 0}) f) :
    ∃ F : ℂ × ℂ → ℂ, ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ F D ∧
      EqOn F f (ambientSubset D {p | g p = 0}) :=
  global_extension_of_restriction_surjective D {p | g p = 0}
    (isClosed_eq (continuousOn_iff_continuous_restrict.mp hg.continuousOn) continuous_const)
    (hypersurface_restriction_surjective_of_cartanB hB D hD g hg) f hf

end
end Ueda.AnalyticSheaf

namespace Ueda.Background
noncomputable section
open AnalyticSheaf

theorem polydiscSteinExtension_of_cartanB_alone
    (hB : CartanTheoremB) : PolydiscSteinExtension := by
  intro a b ha hb g f hg hf
  let D := polydisc a b
  have hregion : ambientSubset D {p | g p = 0} =
      {z | z ∈ Extension.planePolydisc a b ∧ g z = 0} := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p.property, hp⟩
    · rintro ⟨hz, hg⟩; exact ⟨⟨z, hz⟩, hg, rfl⟩
  obtain ⟨F, hF, he⟩ := hypersurface_extension_of_cartanB hB D (polydisc_isStein a b) g
    (contMDiffOn_iff_contDiffOn.mpr (hg.contDiffOn D.isOpen.uniqueDiffOn)) f
    (by simpa only [hregion] using hf)
  refine ⟨F, planeHolomorphicAnalytic_proved _ D.isOpen F hF.contDiffOn, ?_⟩
  simpa only [hregion] using he

end
end Ueda.Background
