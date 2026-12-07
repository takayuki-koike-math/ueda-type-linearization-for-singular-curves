module
public import UedaTypeLinearization.Background.CoherentAnalyticModules
public import UedaTypeLinearization.Background.SteinPlaneDomains
public import UedaTypeLinearization.LocalExtension.SteinRemainderBridge

/-! Cartan B itself on Stein domains in C², and its proved connection to
the old C01 function interface. All coherent module sheaves and all
positive degrees are quantified. Neither extension nor an estimate is
included in the background statement. -/
@[expose] public section
open Set TopologicalSpace CategoryTheory Limits Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Background
open AnalyticSheaf

/-- Cartan's theorem B, in the Stein-domain-in-C² form used by this
project. Coherence has its finite-type and finite-relations definition;
the cohomology is mathlib's actual derived sheaf cohomology. -/
def CartanTheoremB : Prop :=
  ∀ (D : Opens (ℂ × ℂ)), IsStein D →
    ∀ M : SheafOfModules.{0} (structureSheaf (E := ℂ × ℂ) D),
      Coherent (structureSheaf (E := ℂ × ℂ) D) M →
      ∀ q : ℕ, 0 < q →
        Subsingleton (Sheaf.H ((SheafOfModules.toSheaf _).obj M) q)

end Ueda.Background

namespace Ueda.AnalyticSheaf
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem restriction_surjective_of_cartanB
    (hB : Background.CartanTheoremB) (hOka : Background.OkaSecondCoherence)
    (D : Opens (ℂ × ℂ)) (hD : IsStein D) (Z : Set D)
    (hZ : IsClosed Z) (ha : LocallyAnalytic (E := ℂ × ℂ) D Z) :
    Function.Surjective (toSubset (E := ℂ × ℂ) D Z ⊤) := by
  letI : Subsingleton ((restrictionComplex (E := ℂ × ℂ) D Z).X₁.H 1) :=
    hB D hD (idealSheaf D Z) (hOka (ℂ × ℂ) D Z hZ ha) 1 (by decide)
  exact Ueda.Cartan.sections_surjective_of_H1_zero (restrictionComplex_shortExact D Z)
    (isTerminalTop (α := Opens D))

theorem extension_of_cartanB
    (hB : Background.CartanTheoremB) (hOka : Background.OkaSecondCoherence)
    (D : Opens (ℂ × ℂ)) (hD : IsStein D) (Z : Set D)
    (hZ : IsClosed Z) (ha : LocallyAnalytic (E := ℂ × ℂ) D Z)
    (f : ℂ × ℂ → ℂ)
    (hf : LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) (ambientSubset D Z) f) :
    ∃ F : ℂ × ℂ → ℂ, ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ F D ∧
      EqOn F f (ambientSubset D Z) :=
  global_extension_of_restriction_surjective D Z hZ
    (restriction_surjective_of_cartanB hB hOka D hD Z hZ ha) f hf

end
end Ueda.AnalyticSheaf

namespace Ueda.Background
noncomputable section
open AnalyticSheaf

theorem polydiscSteinExtension_of_cartanB
    (hB : CartanTheoremB) (hOka : OkaSecondCoherence)
    (hAnalytic : PlaneHolomorphicAnalytic) : PolydiscSteinExtension := by
  intro a b ha hb g f hg hf
  let D := polydisc a b
  let Z : Set D := {p | g p = 0}
  have hZ : IsClosed Z :=
    isClosed_eq (continuousOn_iff_continuous_restrict.mp hg.continuousOn) continuous_const
  have hloc : LocallyAnalytic (E := ℂ × ℂ) D Z := by
    intro p hp
    refine ⟨D, D.isOpen, p.property, subset_rfl, 1, (fun _ => g), ?_, ?_⟩
    · intro _
      exact contMDiffOn_iff_contDiffOn.mpr (hg.contDiffOn D.isOpen.uniqueDiffOn)
    · intro q _
      simp only [Z, mem_setOf_eq, forall_const]
  have hregion : ambientSubset D Z = {z | z ∈ Extension.planePolydisc a b ∧ g z = 0} := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.property, hp⟩
    · rintro ⟨hz, hg⟩
      exact ⟨⟨z, hz⟩, hg, rfl⟩
  obtain ⟨F, hF, he⟩ := extension_of_cartanB hB hOka D (polydisc_isStein a b) Z hZ hloc f
    (by simpa only [hregion] using hf)
  refine ⟨F, hAnalytic _ D.isOpen F hF.contDiffOn, ?_⟩
  simpa only [hregion] using he

end
end Ueda.Background
