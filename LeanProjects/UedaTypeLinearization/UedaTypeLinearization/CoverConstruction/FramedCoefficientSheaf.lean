module

public import UedaTypeLinearization.CoverConstruction.TwistedGradedSheaf

/-! Coherent principal maps and polynomial frames of the actual Hom
coefficient sheaf, with the ORIGINAL prescribed locally constant unitary
transition functions on the SAME mixed cover. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory
open scoped Topology Manifold ContDiff BigOperators
namespace Ueda.Geometry.FramedMixedCover
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K} (G : FramedMixedCover A)
  (T : Λ → Λ → X → ℂ)
  (hframe : ∀ a b x (hx : x ∈ C ∩ (V a ∩ V b)),
    (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (T a b x))) •
        (frames b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
      (frames a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1)

include hframe

theorem graded_basis_transition (i j : G.Index) (q : ℕ) (x : C)
    (hi : x ∈ (G.gradedGenerator i).region) (hj : x ∈ (G.gradedGenerator j).region) :
    (G.gradedGenerator i).frame q x hi 1 =
      (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (x : X))
        (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) {(x : X)} (T (G.source i) (G.source j) x))) ^ q •
          (G.gradedGenerator j).frame q x hj 1 := by
  let I := centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (x : X)
  let t := holomorphicConstant 𝓘(ℂ, ℂ × ℂ) {(x : X)} (T (G.source i) (G.source j) x)
  have hh : ((G.gradedGenerator i).germ x hi : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) {(x : X)}) -
      t * (G.gradedGenerator j).germ x hj ∈ I ^ 2 := by
    have h : -(t * (G.gradedGenerator j).germ x hj -
        ((G.gradedGenerator i).germ x hi : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) {(x : X)})) ∈ I ^ 2 :=
      (I ^ 2).neg_mem (G.firstOrder T hframe i j x ⟨x.property, hi, hj⟩)
    simpa only [neg_sub] using h
  change Graded.generator I ((G.gradedGenerator i).germ x hi) q 1 = _
  rw [Graded.generator_scalar_change I _ _ t hh, map_pow]
  exact (Graded.generatorReduced I ((G.gradedGenerator j).germ x hj) q).map_smul
    (Ideal.Quotient.mk I t ^ q) 1

theorem twisted_principal_frame
    (hT : CenterTransitionLaw G.domain (G.matrixTransition T))
    (q : ℕ) (i j : G.Index) (U : Opens C)
    (hi : U ≤ centerOpen C (G.domain i) (G.isOpen i))
    (hj : U ≤ centerOpen C (G.domain j) (G.isOpen j))
    (f : GradedGerm.Orders (E := ℂ × ℂ) C q U) :
    TwistedGraded.principal (G.gradedGenerator i) q U hi
      (transportCoherentOrder G.domain G.isOpen (G.matrixTransition T) hT i j U hi hj q f) =
        TwistedGraded.principal (G.gradedGenerator j) q U hj f := by
  apply (TwistedGraded.chartEquiv (G.gradedGenerator i) q U hi).injective
  change TwistedGraded.applyBasis (G.gradedGenerator i) q U hi
    (TwistedGraded.ofChart (G.gradedGenerator i) q U hi _) = _
  rw [TwistedGraded.applyBasis_ofChart]
  apply Subtype.ext
  funext x
  have hb : ((G.gradedGenerator i).basisSection 1 U hi).val x =
      Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (x.val : X))
        (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) {(x.val : X)} (T (G.source i) (G.source j) x.val)) •
          ((G.gradedGenerator j).basisSection 1 U hj).val x := by
    rw [← GradedGerm.Generator.frame_one, ← GradedGerm.Generator.frame_one]
    simpa only [pow_one] using G.graded_basis_transition T hframe i j 1 x.val (hi x.property) (hj x.property)
  change GradedGerm.principal C q U _ x =
    (TwistedGraded.principal (G.gradedGenerator j) q U hj f).val x
      (((G.gradedGenerator i).basisSection 1 U hi).val x)
  rw [hb, map_smul]
  have he := congrFun (congrArg Subtype.val
    (TwistedGraded.applyBasis_ofChart (G.gradedGenerator j) q U hj
      (GradedGerm.principalSection C q U f))) x
  change (TwistedGraded.principal (G.gradedGenerator j) q U hj f).val x
    (((G.gradedGenerator j).basisSection 1 U hj).val x) = _ at he
  rw [he]
  change Graded.mk _ q ⟨(transportRegionVector G.domain G.isOpen
    (G.matrixTransition T) i j U hi hj f.val) 0 x, _⟩ =
      holomorphicConstant 𝓘(ℂ, ℂ × ℂ) {(x.val : X)} (T (G.source i) (G.source j) x.val) •
        Graded.mk _ q ⟨f.val 0 x, f.property.2 0 x⟩
  rw [← map_smul]
  congr 1
  apply Subtype.ext
  simp [transportRegionVector, regionTransition, matrixTransition, Fin.sum_univ_one]

/-- Completed universal associated-graded record for the actual TWISTED
sheaf; no discrepancy-specific or higher-type input occurs. -/
def coherentGradedPrincipal
    (hT : CenterTransitionLaw G.domain (G.matrixTransition T)) (q : ℕ) :
    CoherentGradedPrincipal (I := 𝓘(ℂ, ℂ × ℂ)) G.domain G.isOpen (G.matrixTransition T) hT
      (TwistedGraded.sectionSheaf (E := ℂ × ℂ) C q) q where
  principal i U hU := TwistedGraded.principal (G.gradedGenerator i) q U hU
  kernel i U hU := TwistedGraded.principal_kernel (G.gradedGenerator i) q U hU
  restrict i U V hU hVU f := TwistedGraded.principal_restrict (G.gradedGenerator i) q hU hVU f
  frame i j U hi hj f := G.twisted_principal_frame T hframe hT q i j U hi hj f

end
end Ueda.Geometry.FramedMixedCover
