module

public import UedaTypeLinearization.CoverConstruction.ReducedScalarFunctions

/-! Every locally ambient-holomorphic function on the reduced centre
is the numerical function of a unique actual O_C section. This is the
reverse comparison needed to turn function-valued Cech solutions into
the same actual coefficient sections. No extension theorem is assumed. -/

@[expose] public section
open Set Filter TopologicalSpace CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Conormal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

theorem exists_scalarSection_of_locallyHolomorphic (Z : Set X) (U : Opens Z)
    (a : X → ℂ) (ha : LocallyHolomorphicOnSubset 𝓘(ℂ, E) (ambientCenterRegion Z U) a) :
    ∃ s : ScalarSection (E := E) Z U,
      EqOn (scalarFunction Z U s) a (ambientCenterRegion Z U) := by
  classical
  obtain ⟨D, hD, hUD⟩ := isOpen_induced_iff.mp U.isOpen
  have hex (p : U) : ∃ (W : Set X) (hW : IsOpen W) (_ : (p.val : X) ∈ W)
      (f : X → ℂ) (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f W),
      (∀ x (hx : x ∈ Z ∩ W), (⟨x, hx.1⟩ : Z) ∈ U) ∧ EqOn f a (Z ∩ W) := by
    obtain ⟨B, hB, hpB, f, hf, he⟩ := ha p.val ⟨p.val, p.property, rfl⟩
    have hpD : (p.val : X) ∈ D := by
      change p.val ∈ Subtype.val ⁻¹' D
      rw [hUD]
      exact p.property
    have htrace : ∀ x (hx : x ∈ Z ∩ (D ∩ B)), (⟨x, hx.1⟩ : Z) ∈ U := by
      intro x hx
      change (⟨x, hx.1⟩ : Z) ∈ (U : Set Z)
      rw [← hUD]
      exact hx.2.1
    refine ⟨D ∩ B, hD.inter hB, ⟨hpD, hpB⟩, f, hf.mono inter_subset_right, htrace, ?_⟩
    intro x hx
    exact he ⟨⟨⟨x, hx.1⟩, htrace x hx, rfl⟩, hx.2.2⟩
  choose W hW hpW f hf htrace he using hex
  let s₀ : ∀ p : U, PointRing (E := E) Z p.val := fun p =>
    Ideal.Quotient.mk _ (Main.scalarPointGerm (W p) (hW p) (f p) (hf p) p.val (hpW p))
  have hs : (scalarLocal (E := E) Z).pred s₀ := by
    intro p
    let B : Opens Z := centerOpen Z (W p) (hW p)
    have hBU : B ≤ U := fun x hx => htrace p x ⟨x.property, hx⟩
    let A : ScalarRepresentative (E := E) Z B :=
      ⟨W p, hW p, fun r => r.property, f p, hf p⟩
    refine ⟨B, hpW p, homOfLE hBU, A, ?_⟩
    funext r
    let rU : U := ⟨r.val, hBU r.property⟩
    apply Ideal.Quotient.eq.mpr
    apply (mem_centerStalkIdeal_representative 𝓘(ℂ, E) Z r.val _
      (fun x => f p x - f rU x) rfl).mpr
    filter_upwards [nhdsWithin_le_nhds ((hW p).mem_nhds r.property),
      nhdsWithin_le_nhds ((hW rU).mem_nhds (hpW rU)), self_mem_nhdsWithin] with x hxP hxR hxZ
    rw [he p ⟨hxZ, hxP⟩, he rU ⟨hxZ, hxR⟩, sub_self]
  refine ⟨⟨s₀, hs⟩, ?_⟩
  rintro x ⟨p, hp, rfl⟩
  rw [scalarFunction_at Z U _ ⟨p, hp⟩]
  exact he ⟨p, hp⟩ ⟨p.property, hpW ⟨p, hp⟩⟩

def scalarSectionOfFunction (Z : Set X) (U : Opens Z)
    (a : X → ℂ) (ha : LocallyHolomorphicOnSubset 𝓘(ℂ, E) (ambientCenterRegion Z U) a) :
    ScalarSection (E := E) Z U := (exists_scalarSection_of_locallyHolomorphic Z U a ha).choose

theorem scalarSectionOfFunction_spec (Z : Set X) (U : Opens Z)
    (a : X → ℂ) (ha : LocallyHolomorphicOnSubset 𝓘(ℂ, E) (ambientCenterRegion Z U) a) :
    EqOn (scalarFunction Z U (scalarSectionOfFunction Z U a ha)) a (ambientCenterRegion Z U) :=
  (exists_scalarSection_of_locallyHolomorphic Z U a ha).choose_spec

theorem scalarSectionOfFunction_unique (Z : Set X) (U : Opens Z)
    (a : X → ℂ) (ha : LocallyHolomorphicOnSubset 𝓘(ℂ, E) (ambientCenterRegion Z U) a)
    (s : ScalarSection (E := E) Z U)
    (hs : EqOn (scalarFunction Z U s) a (ambientCenterRegion Z U)) :
    s = scalarSectionOfFunction Z U a ha :=
  scalarFunction_eqOn_injective Z U _ _ (fun _ hx => (hs hx).trans
    (scalarSectionOfFunction_spec Z U a ha hx).symm)

end
end Ueda.Conormal
