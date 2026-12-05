module

public import UedaTypeLinearization.CoverConstruction.ConnectedSingularPatches

/-! The same prescribed-frame mixed cover, now constructed with connected
centre traces. This closes the extra connectedness input of Round25. -/

@[expose] public section
open Set Metric Filter
open scoped Topology Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}

theorem FramedMixedCover.center_connected_of_singular
    {A : Conormal.FramedAuxiliaryCover C p V hV frames K} (G : FramedMixedCover A)
    (hconn : ∀ j, IsConnected (G.family.traced.family.patch j).center) :
    ∀ i, IsConnected (C ∩ G.domain i) := by
  intro i
  change IsConnected (C ∩ G.mixed.domain i)
  rw [← G.mixed.center_eq_inter i]
  cases i with
  | inl j => exact hconn j
  | inr k => exact (G.mixed.shrinking.regularPatch G.mixed.width
      G.mixed.width_pos G.mixed.width_lt k).center_connected

structure ConnectedFramedMixedCover
    (A : Conormal.FramedAuxiliaryCover C p V hV frames K) where
  cover : FramedMixedCover A
  connected : ∀ i, IsConnected (C ∩ cover.domain i)

theorem exists_connectedFramedMixedCover
    (hStein : Background.PolydiscSteinExtension)
    (hPrep : Background.PlaneWeierstrassPreparation)
    (hSimple : Background.ReducedWeierstrassSimpleFibres)
    (hAna : Background.PlaneHolomorphicAnalytic)
    (hRed : Background.ReducedCurveGeneratorsReduced X)
    (hJac : Background.RegularCurveGeneratorDerivative X)
    (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (hp : Function.Injective p) (hpC : ∀ j, p j ∈ C)
    (hSing : Set.range p = singularSet C)
    (A : Conormal.FramedAuxiliaryCover C p V hV frames K) :
    Nonempty (ConnectedFramedMixedCover A) := by
  have hpO : ∀ j, p j ∈ A.domain (A.singularIndex j) := by
    intro j
    exact (A.singular_mem_iff j (A.singularIndex j)).mpr rfl
  obtain ⟨F, hF⟩ := Extension.exists_connectedCollarReadyTracedFamily hStein hPrep hSimple p hp
    (fun j => A.domain (A.singularIndex j)) (fun j => A.isOpen (A.singularIndex j)) hpO
    (fun j => A.func (A.singularIndex j))
    (fun j => analytic_surfaceEquation hAna (p j) _ (A.isOpen (A.singularIndex j)) _
      (A.holomorphic (A.singularIndex j)))
    (fun j => (A.zero_iff _ _ (hpO j)).mpr (hpC j))
    (fun j => framedGenerator_reduced hRed hC A _ _ ⟨hpC j, hpO j⟩)
  obtain ⟨t, M, η, hη, hηw, hηc, htest⟩ := F.exists_auxiliary_mixedCover
    (fun j => A.isOpen (A.singularIndex j)) hcompact
    (fun j => A.zero_iff (A.singularIndex j))
    A.domain A.func A.singularIndex (fun _ => subset_rfl) (fun _ _ _ => rfl)
    A.zero_iff (by
      intro x hx
      apply framedGenerator_regularEquation hJac A x hx.1
      by_contra h
      exact hx.2 (hSing.symm ▸ show x ∈ singularSet C from ⟨hx.1, h⟩))
  let G : FramedMixedCover A := ⟨F, t, M, η, hη, hηw, hηc, htest⟩
  exact ⟨⟨G, G.center_connected_of_singular hF⟩⟩

theorem exists_geometric_connectedFramedMixedCover
    (hStein : Background.PolydiscSteinExtension)
    (hPrep : Background.PlaneWeierstrassPreparation)
    (hSimple : Background.ReducedWeierstrassSimpleFibres)
    (hAna : Background.PlaneHolomorphicAnalytic)
    (hCartier : Background.ReducedCurveLocalEquations X)
    (hRed : Background.ReducedCurveGeneratorsReduced X)
    (hSing : Background.ReducedCurveSingularLocus X)
    (hJac : Background.RegularCurveGeneratorDerivative X)
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (V : Λ → Set X) (hV : ∀ a, IsOpen (V a)) (hcover : C ⊆ ⋃ a, V a)
    (frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))) :
    letI : Fintype ↥(singularSet C) := singularFintype hSing hC hcompact
    ∃ t : Finset (Σ a : Λ, ↥(C ∩ V a)),
      ∃ A : Conormal.FramedAuxiliaryCover C (fun p : singularSet C => (p : X)) V hV frames
        (↥(singularSet C) ⊕ ↥t), Nonempty (ConnectedFramedMixedCover A) := by
  classical
  letI : Fintype ↥(singularSet C) := singularFintype hSing hC hcompact
  obtain ⟨t, ⟨A⟩⟩ := exists_geometric_framedAuxiliaryCover hCartier C hC hcompact
    (fun p : singularSet C => (p : X)) Subtype.val_injective (fun p => p.property.1)
    V hV hcover frames
  exact ⟨t, A, exists_connectedFramedMixedCover hStein hPrep hSimple hAna hRed hJac hC hcompact
    Subtype.val_injective (fun p => p.property.1) (singular_range C) A⟩

end
end Ueda.Geometry
