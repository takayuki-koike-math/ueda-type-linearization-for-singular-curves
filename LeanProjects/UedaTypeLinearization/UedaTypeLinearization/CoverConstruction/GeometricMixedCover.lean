module

public import UedaTypeLinearization.CoverConstruction.GeometricFramedEquations

/-! A single finite mixed cover, constructed from ordinary reduced-curve
geometry and the prescribed conormal sheaf frames. Every local equation,
regular product chart, singular extension and common testing radius is
an output. The manuscript's remaining coefficient/Taylor/estimate inputs
are not supplied by this result. -/

@[expose] public section
open Set Metric Filter
open scoped Topology Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}

/-- Output, with the same auxiliary functions used in both the singular
and regular constructions. The regular index is the actual finite set of
charts selected by the established covering theorem. -/
structure FramedMixedCover (A : Conormal.FramedAuxiliaryCover C p V hV frames K) where
  family : Extension.CollarReadyTracedFamily p
    (fun j => A.func (A.singularIndex j)) (fun j => A.domain (A.singularIndex j))
  regularSet : Finset (Extension.AuxiliaryRegularChart family.traced.family
    A.domain A.func A.singularIndex C)
  mixed : Extension.MixedAmbientCover family.traced.family
    (fun k : ↥regularSet => k.val.product)
  eta : ℝ
  eta_pos : 0 < eta
  eta_lt_width : eta < mixed.width
  eta_lt_collar : eta < family.traced.family.collarWidth
  all_target_testing : ∀ (j : ↥regularSet) (i : J ⊕ ↥regularSet) (x : X),
    x ∈ mixed.center (Sum.inr j) ∩ mixed.shrinking.star i →
    ∀ w ∈ closedBall (0 : ℂ) eta,
      j.val.product.chart.symm ((j.val.product.chart x).1, w) ∈
        mixed.domain (Sum.inr j) ∩ mixed.domain i

theorem exists_framedMixedCover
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
    Nonempty (FramedMixedCover A) := by
  have hpO : ∀ j, p j ∈ A.domain (A.singularIndex j) := by
    intro j
    exact (A.singular_mem_iff j (A.singularIndex j)).mpr rfl
  obtain ⟨F, t, M, η, hη, hηw, hηc, htest⟩ :=
    Extension.exists_prescribed_mixedCover_with_all_testing hStein hPrep hSimple p hp
      (fun j => A.domain (A.singularIndex j)) (fun j => A.isOpen (A.singularIndex j)) hpO
      (fun j => A.func (A.singularIndex j))
      (fun j => analytic_surfaceEquation hAna (p j) _ (A.isOpen (A.singularIndex j)) _
        (A.holomorphic (A.singularIndex j)))
      (fun j => (A.zero_iff _ _ (hpO j)).mpr (hpC j))
      (fun j => framedGenerator_reduced hRed hC A _ _ ⟨hpC j, hpO j⟩)
      C hcompact (fun j => A.zero_iff (A.singularIndex j))
      A.domain A.func A.singularIndex (fun _ => subset_rfl) (fun _ _ _ => rfl)
      A.zero_iff (by
        intro x hx
        apply framedGenerator_regularEquation hJac A x hx.1
        by_contra h
        exact hx.2 (hSing.symm ▸ show x ∈ singularSet C from ⟨hx.1, h⟩))
  exact ⟨⟨F, t, M, η, hη, hηw, hηc, htest⟩⟩

/-- End-to-end geometric entry. The finite singular index, all ordinary
defining functions and every piece of the same mixed cover are produced
here; only the standard facts explicitly listed above are assumed. -/
theorem exists_geometric_framedMixedCover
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
        (↥(singularSet C) ⊕ ↥t), Nonempty (FramedMixedCover A) := by
  classical
  letI : Fintype ↥(singularSet C) := singularFintype hSing hC hcompact
  obtain ⟨t, ⟨A⟩⟩ := exists_geometric_framedAuxiliaryCover hCartier C hC hcompact
    (fun p : singularSet C => (p : X)) Subtype.val_injective (fun p => p.property.1)
    V hV hcover frames
  exact ⟨t, A, exists_framedMixedCover hStein hPrep hSimple hAna hRed hJac hC hcompact
    Subtype.val_injective (fun p => p.property.1) (singular_range C) A⟩

namespace FramedMixedCover
variable {A : Conormal.FramedAuxiliaryCover C p V hV frames K} (G : FramedMixedCover A)

abbrev Index := J ⊕ ↥G.regularSet

def auxiliaryIndex : G.Index → K :=
  Extension.PrescribedMixedCover.indexMap (fun k : ↥G.regularSet => k.val)

def source (i : G.Index) : Λ := A.source (G.auxiliaryIndex i)

def domain (i : G.Index) : Set X := G.mixed.domain i

def func (i : G.Index) : X → ℂ := A.func (G.auxiliaryIndex i)

theorem isOpen (i : G.Index) : IsOpen (G.domain i) := G.mixed.domain_open i

theorem covers : C ⊆ ⋃ i, G.domain i := G.mixed.ambient_covers

theorem subordinate_auxiliary (i : G.Index) : G.domain i ⊆ A.domain (G.auxiliaryIndex i) :=
  Extension.PrescribedMixedCover.subordinate (fun k : ↥G.regularSet => k.val) G.mixed
    (fun _ => subset_rfl) i

theorem subordinate (i : G.Index) : G.domain i ⊆ V (G.source i) :=
  (G.subordinate_auxiliary i).trans (A.subordinate _)

theorem holomorphic (i : G.Index) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (G.func i) (G.domain i) :=
  (A.holomorphic _).mono (G.subordinate_auxiliary i)

theorem zero_iff (i : G.Index) (x : X) (hx : x ∈ G.domain i) : G.func i x = 0 ↔ x ∈ C :=
  A.zero_iff _ x (G.subordinate_auxiliary i hx)

theorem generates (i : G.Index) (x : X) (hx : x ∈ C ∩ G.domain i) :
    Ideal.span {Main.scalarPointGerm (G.domain i) (G.isOpen i) (G.func i) (G.holomorphic i) x hx.2} =
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x :=
  A.generates _ x ⟨hx.1, G.subordinate_auxiliary i hx.2⟩

/-- The original frame, not an unspecified isomorphic flat structure. -/
theorem induces (i : G.Index) (x : X) (hx : x ∈ C ∩ G.domain i) :
    conormalClassOfFunction C (G.domain i) (G.isOpen i) (G.func i) (G.holomorphic i)
      (fun q hq => (G.zero_iff i q hq.2).mpr hq.1) x hx =
      (frames (G.source i)).atPoint ⟨⟨x, hx.1⟩, G.subordinate i hx.2⟩ 1 :=
  A.induces _ x ⟨hx.1, G.subordinate_auxiliary i hx.2⟩

theorem regular_equation (k : ↥G.regularSet) :
    EqOn k.val.product.normalCoordinate (G.func (Sum.inr k)) (G.domain (Sum.inr k)) :=
  Extension.PrescribedMixedCover.regular_equation (fun k : ↥G.regularSet => k.val) G.mixed k

def tuple (i : G.Index) : X → EuclideanSpace ℂ (Fin 1) := A.tuple (G.auxiliaryIndex i)

theorem tuple_holomorphic (i : G.Index) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 1)) ∞ (G.tuple i) (G.domain i) :=
  (A.tuple_holomorphic _).mono (G.subordinate_auxiliary i)

theorem tuple_generates (i : G.Index) (x : X) (hx : x ∈ C ∩ G.domain i) :
    Ideal.span (Set.range (manifoldPointCoordinates (G.domain i) (G.isOpen i)
      (G.tuple i) (G.tuple_holomorphic i) x hx.2)) = centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x :=
  A.tuple_generates _ x ⟨hx.1, G.subordinate_auxiliary i hx.2⟩

def matrixTransition (T : Λ → Λ → X → ℂ) (i j : G.Index)
    (x : StalkOverlapPoints C G.domain i j) : Matrix (Fin 1) (Fin 1) ℂ :=
  fun _ _ => T (G.source i) (G.source j) x

theorem hasType_one (T : Λ → Λ → X → ℂ)
    (hframe : ∀ a b x (hx : x ∈ C ∩ (V a ∩ V b)),
      (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
        (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (T a b x))) •
          (frames b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
        (frames a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1) :
    HasType (fixedSectionStalkCover 𝓘(ℂ, ℂ × ℂ) C G.domain G.isOpen (G.matrixTransition T)) 1
      (sectionPolynomialSystem C G.domain G.isOpen (G.matrixTransition T)
        G.tuple G.tuple_holomorphic) :=
  prescribed_type_on_refinement C A.domain G.domain A.isOpen G.isOpen G.auxiliaryIndex
    G.subordinate_auxiliary (A.matrixTransition T) A.tuple A.tuple_holomorphic 1
    (A.hasType_one T hframe)

theorem firstOrder (T : Λ → Λ → X → ℂ)
    (hframe : ∀ a b x (hx : x ∈ C ∩ (V a ∩ V b)),
      (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
        (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (T a b x))) •
          (frames b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
        (frames a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1)
    (i j : G.Index) (x : X) (hx : x ∈ C ∩ (G.domain i ∩ G.domain j)) :
    holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (T (G.source i) (G.source j) x) *
        Main.scalarPointGerm (G.domain j) (G.isOpen j) (G.func j) (G.holomorphic j) x hx.2.2 -
      Main.scalarPointGerm (G.domain i) (G.isOpen i) (G.func i) (G.holomorphic i) x hx.2.1 ∈
        centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x ^ 2 :=
  A.firstOrder T hframe _ _ x
    ⟨hx.1, G.subordinate_auxiliary i hx.2.1, G.subordinate_auxiliary j hx.2.2⟩

/-- Local constancy is retained on the FULL ambient overlaps. No
connectedness or one-constant-per-overlap condition is introduced. -/
theorem transition_locally_constant (T : Λ → Λ → X → ℂ)
    (hlc : ∀ a b, IsLocallyConstant (fun x : ↥(V a ∩ V b) => T a b x)) (i j : G.Index) :
    IsLocallyConstant (fun x : ↥(G.domain i ∩ G.domain j) => T (G.source i) (G.source j) x) :=
  (hlc _ _).comp_continuous (continuous_subtypeVal.subtype_mk
    (fun x => ⟨G.subordinate i x.property.1, G.subordinate j x.property.2⟩))

theorem transition_unit_norm (T : Λ → Λ → X → ℂ)
    (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)
    (i j : G.Index) (x : X) (hx : x ∈ G.domain i ∩ G.domain j) :
    ‖T (G.source i) (G.source j) x‖ = 1 :=
  hunit _ _ x ⟨G.subordinate i hx.1, G.subordinate j hx.2⟩

theorem transition_root (T : Λ → Λ → X → ℂ) (m : ℕ)
    (hroot : ∀ a b x, x ∈ V a ∩ V b → (T a b x) ^ m = 1)
    (i j : G.Index) (x : X) (hx : x ∈ G.domain i ∩ G.domain j) :
    (T (G.source i) (G.source j) x) ^ m = 1 :=
  hroot _ _ x ⟨G.subordinate i hx.1, G.subordinate j hx.2⟩

theorem transition_diagonal (T : Λ → Λ → X → ℂ)
    (hdiag : ∀ a x, x ∈ V a → T a a x = 1)
    (i : G.Index) (x : X) (hx : x ∈ G.domain i) :
    T (G.source i) (G.source i) x = 1 := hdiag _ x (G.subordinate i hx)

theorem transition_cocycle (T : Λ → Λ → X → ℂ)
    (hcocycle : ∀ a b c x, x ∈ V a ∩ V b ∩ V c → T a b x * T b c x = T a c x)
    (i j k : G.Index) (x : X) (hx : x ∈ G.domain i ∩ G.domain j ∩ G.domain k) :
    T (G.source i) (G.source j) x * T (G.source j) (G.source k) x =
      T (G.source i) (G.source k) x :=
  hcocycle _ _ _ x ⟨⟨G.subordinate i hx.1.1, G.subordinate j hx.1.2⟩, G.subordinate k hx.2⟩

theorem centerTransitionLaw (T : Λ → Λ → X → ℂ)
    (hlc : ∀ a b, IsLocallyConstant (fun x : ↥(V a ∩ V b) => T a b x))
    (hcocycle : ∀ a b c x, x ∈ V a ∩ V b ∩ V c → T a b x * T b c x = T a c x) :
    CenterTransitionLaw G.domain (G.matrixTransition T) := by
  constructor
  · intro i j x
    have heq := locallyConstant_on_open_eventually_eq (G.domain i ∩ G.domain j)
      ((G.isOpen i).inter (G.isOpen j)) (T (G.source i) (G.source j))
      (G.transition_locally_constant T hlc i j) (x : X) x.property.2
    obtain ⟨B, hB, ho, hx⟩ := mem_nhds_iff.mp heq
    exact ⟨B, ho, hx, fun y hy => by
      funext r c
      exact hB hy⟩
  · intro i j k x hi hj hk
    ext r c
    simpa only [matrixTransition, Matrix.mul_apply, Fin.sum_univ_one] using
      G.transition_cocycle T hcocycle i j k x ⟨⟨hi, hj⟩, hk⟩

/-- Regular members meeting a singular member retain its very same
original frame label, hence their transition is one on center overlaps. -/
theorem regular_singular_transition_one (T : Λ → Λ → X → ℂ)
    (hdiag : ∀ a x, x ∈ V a → T a a x = 1)
    (k : ↥G.regularSet) (j : J)
    (x : StalkOverlapPoints C G.domain (Sum.inr k) (Sum.inl j)) :
    T (G.source (Sum.inr k)) (G.source (Sum.inl j)) x = 1 := by
  have hsame : G.auxiliaryIndex (Sum.inr k) = G.auxiliaryIndex (Sum.inl j) := by
    apply Extension.PrescribedMixedCover.matching_indices
      (fun k : ↥G.regularSet => k.val) G.mixed k j
    refine ⟨x, ?_, ?_⟩
    · rw [G.mixed.center_eq_inter]
      exact ⟨x.property.1, x.property.2.1⟩
    · rw [G.mixed.center_eq_inter]
      exact ⟨x.property.1, x.property.2.2⟩
  have hsrc : G.source (Sum.inr k) = G.source (Sum.inl j) := congrArg A.source hsame
  rw [hsrc]
  exact hdiag _ _ (G.subordinate _ x.property.2.2)

/-- The original coefficient bound is simultaneous for all degrees and
all singular/regular members of this very same mixed cover. -/
theorem degreeExtension (q : ℕ) :
    DegreePolynomialExtension (ι := Fin 1) 𝓘(ℂ, ℂ × ℂ) C G.domain
      G.mixed.regular G.mixed.retraction q G.family.traced.family.bound :=
  G.mixed.degreeExtension q

theorem local_noetherian (hNoeth : Background.SurfacePointNoetherian X)
    (x : X) : IsNoetherianRing ↥(HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({x} : Set X)) := hNoeth x

end FramedMixedCover
end
end Ueda.Geometry
