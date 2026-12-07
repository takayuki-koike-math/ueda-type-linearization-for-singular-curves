module
public import UedaTypeLinearization.Coherence.IdealFiniteType
public import UedaTypeLinearization.Coherence.FiniteTypeSubobjects

/-! The full vanishing ideal of a single holomorphic equation is coherent,
including points where the equation vanishes identically near the point. -/
@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite Limits
open scoped Manifold ContDiff
namespace Ueda.AnalyticSheaf
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem hypersurface_local_equations {X : Type} [TopologicalSpace X]
    [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
    (D : Opens X) (g : X → ℂ)
    (hg : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ g D)
    (p : D) (hp : g p = 0) :
    Nonempty (Conormal.DefiningEquationAt (E := ℂ × ℂ)
      (ambientSubset D {q | g q = 0}) ⟨p, ⟨p, hp, rfl⟩⟩) := by
  let C := ambientSubset D {q | g q = 0}
  have hzero (q : X) (hq : q ∈ D) : g q = 0 ↔ q ∈ C := by
    constructor
    · intro h; exact ⟨⟨q, hq⟩, h, rfl⟩
    · rintro ⟨r, hr, rfl⟩; exact hr
  have hlocal (q : X) (hq : q ∈ C) : Oka.LocalAnalyticPresentation C q := by
    obtain ⟨r, hr, rfl⟩ := hq
    refine ⟨D, D.isOpen, r.property, 1, (fun _ => g), (fun _ => hg), ?_⟩
    intro x hx
    simpa only [forall_const] using (hzero x hx).symm
  apply Oka.uniform_equation_of_principal_stalks C hlocal
  intro q hq
  obtain ⟨r, hr, rfl⟩ := hq
  exact Oka.stalk_principal_of_hypersurface C r ⟨r, hr, rfl⟩ D D.isOpen r.property g hg hzero

theorem hypersurface_ideal_coherent (D : Opens (ℂ × ℂ)) (g : ℂ × ℂ → ℂ)
    (hg : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ g D) :
    Coherent (structureSheaf (E := ℂ × ℂ) D) (idealSheaf D {q | g q = 0}) := by
  apply plane_ideal_coherent_of_finiteType
  apply ideal_isFiniteType_of_local_equations
  · exact isClosed_eq (continuousOn_iff_continuous_restrict.mp hg.continuousOn) continuous_const
  · exact hypersurface_local_equations D g hg

end
end Ueda.AnalyticSheaf
