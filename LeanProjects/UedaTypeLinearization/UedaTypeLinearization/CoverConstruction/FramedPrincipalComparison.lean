module

public import UedaTypeLinearization.CoverConstruction.TransversePrincipalSymbol
public import UedaTypeLinearization.CoverConstruction.GradedGermSheaf
public import UedaTypeLinearization.Main.GeneratorComparison

/-! Principal symbols on the SAME framed mixed cover. Ambient ideal-power
classes are restricted by the actual transverse chart and then read by
their normalized Taylor coefficient. The specified equation supplies the
graded frame, and the comparison is universal in the input germ. -/

@[expose] public section
open Set TopologicalSpace Filter
open scoped Topology Manifold ContDiff BigOperators
namespace Ueda.Conormal
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

theorem centerStalkIdeal_eq_bot_of_interior (Z : Set X) (x : X) (hx : x ∈ interior Z) :
    centerStalkIdeal 𝓘(ℂ, E) Z x = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro f hf
  apply Ideal.mem_bot.mpr
  obtain ⟨g, hg, hh⟩ := f.property
  have hz := (mem_centerStalkIdeal_representative 𝓘(ℂ, E) Z x f g hg).mp hf
  have hn : nhdsWithin x Z = 𝓝 x := nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hx)
  rw [hn] at hz
  apply Subtype.ext
  rw [← hg]
  exact Germ.coe_eq.mpr (by simpa only [nhdsSet_singleton, Filter.EventuallyEq] using hz)

/-- A genuine rank-one conormal frame itself rules out interior points of
the centre. Thus cancellation needs no new thin-centre background input. -/
theorem Frame.point_not_interior {Z : Set X} {U : Opens Z}
    (F : Frame (E := E) Z U) (p : U) : (p.val : X) ∉ interior Z := by
  intro hp
  let I := centerStalkIdeal 𝓘(ℂ, E) Z (p.val : X)
  have hI : I = ⊥ := centerStalkIdeal_eq_bot_of_interior Z p.val hp
  have hz : F.atPoint p 1 = 0 := by
    obtain ⟨f, hf⟩ := I.toCotangent_surjective (F.atPoint p 1)
    have hf0 : f = 0 := by
      apply Subtype.ext
      exact Ideal.mem_bot.mp (hI ▸ f.property)
    rw [← hf, hf0, map_zero]
  have he : (1 : PointRing (E := E) Z p.val) = 0 :=
    (F.atPoint p).injective (by simpa only [map_zero] using hz)
  have hm : (1 : HolomorphicAlong 𝓘(ℂ, E) {(p.val : X)}) ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp he
  have hh : (1 : HolomorphicAlong 𝓘(ℂ, E) {(p.val : X)}) = 0 := Ideal.mem_bot.mp (hI ▸ hm)
  have hv := congrArg (holomorphicValue 𝓘(ℂ, E) (p.val : X) (by simp)) hh
  exact one_ne_zero (by simpa only [map_one, map_zero] using hv)

end
end Ueda.Conormal

namespace Ueda.Geometry.FramedMixedCover
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K} (G : FramedMixedCover A)

include G in
theorem center_has_empty_interior : interior C = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (G.covers (interior_subset hx))
  exact (frames (G.source i)).point_not_interior
    ⟨⟨x, interior_subset hx⟩, G.subordinate i hi⟩ hx

def definingGerm (i : G.Index) (x : X) (hx : x ∈ C ∩ G.domain i) :
    centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x :=
  ⟨Main.scalarPointGerm (G.domain i) (G.isOpen i) (G.func i) (G.holomorphic i) x hx.2,
    scalarPointGerm_mem_center_of_vanishing C (G.domain i) (G.isOpen i) (G.func i)
      (G.holomorphic i) (fun y hy => (G.zero_iff i y hy.2).mpr hy.1) x hx⟩

theorem definingGerm_generates (i : G.Index) (x : X) (hx : x ∈ C ∩ G.domain i) :
    Ideal.span {(G.definingGerm i x hx : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) {x})} =
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x := G.generates i x hx

theorem definingGerm_cancel
    (i : G.Index) (x : X) (hx : x ∈ C ∩ G.domain i) :
    Function.Injective (fun a : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) {x} =>
      a * (G.definingGerm i x hx : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) {x})) :=
  Main.scalarPointGerm_mul_injective_of_empty_interior C (G.domain i) G.center_has_empty_interior
    (G.isOpen i) (G.func i) (G.holomorphic i)
    (fun y hy hny hz => hny ((G.zero_iff i y hy).mp hz)) x hx.2

def gradedFrame (i : G.Index) (x : X)
    (hx : x ∈ C ∩ G.domain i) (q : ℕ) :
    Conormal.PointRing (E := ℂ × ℂ) C ⟨x, hx.1⟩ ≃ₗ[HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) {x}]
      GradedGerm.Point (E := ℂ × ℂ) C q ⟨x, hx.1⟩ :=
  Graded.generatorEquiv _ (G.definingGerm i x hx) (G.definingGerm_generates i x hx)
    (G.definingGerm_cancel i x hx) q

def gradedReducedFrame (i : G.Index) (x : X)
    (hx : x ∈ C ∩ G.domain i) (q : ℕ) :
    Conormal.PointRing (E := ℂ × ℂ) C ⟨x, hx.1⟩ ≃ₗ[Conormal.PointRing (E := ℂ × ℂ) C ⟨x, hx.1⟩]
      GradedGerm.Point (E := ℂ × ℂ) C q ⟨x, hx.1⟩ :=
  Graded.generatorReducedEquiv _ (G.definingGerm i x hx) (G.definingGerm_generates i x hx)
    (G.definingGerm_cancel i x hx) q

/-- At degree one the constructed graded basis is precisely the
ORIGINALLY prescribed conormal frame. -/
theorem gradedFrame_degree_one (i : G.Index) (x : X)
    (hx : x ∈ C ∩ G.domain i) :
    Graded.oneCotangentEquiv _ (G.gradedFrame i x hx 1 1) =
      (frames (G.source i)).atPoint ⟨⟨x, hx.1⟩, G.subordinate i hx.2⟩ 1 := by
  change Graded.oneCotangentEquiv _ (Graded.generator _ (G.definingGerm i x hx) 1 1) = _
  rw [Graded.oneCotangentEquiv_generator]
  exact G.induces i x hx

def sliceGraded (j : ↥G.regularSet) (x : X) (hx : x ∈ G.mixed.center (Sum.inr j)) (q : ℕ) :
    GradedGerm.Point (E := ℂ × ℂ) C q ⟨x, hx.1⟩ →ₛₗ[G.slicePointPullback j x hx]
      Graded.Piece Transverse.ideal q :=
  Graded.map _ _ (G.slicePointPullback j x hx)
    (fun f hf => Transverse.pointPullback_mem _ _ _ _ hx.1 f hf) q

def sliceSymbol (j : ↥G.regularSet) (x : X) (hx : x ∈ G.mixed.center (Sum.inr j)) (q : ℕ) :
    GradedGerm.Point (E := ℂ × ℂ) C q ⟨x, hx.1⟩ →+ ℂ :=
  (Transverse.symbol q).toAddMonoidHom.comp (G.sliceGraded j x hx q).toAddMonoidHom

@[simp] theorem sliceSymbol_mk (j : ↥G.regularSet) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j)) (q : ℕ)
    (f : ↥(centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x ^ q)) :
    G.sliceSymbol j x hx q (Graded.mk _ q f) =
      Transverse.germCoefficient (G.slicePointPullback j x hx f) q := rfl

theorem slicePointPullback_definingGerm (j : ↥G.regularSet) (k : G.Index) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k) :
    G.slicePointPullback j x hx.1
      (G.definingGerm (Sum.inr j) x ⟨hx.1.1, (G.testing_point_domains j k hx).1⟩) =
        Transverse.coordinate := G.sliceSection_source j k hx

/-- Coefficients are values of reduced ambient coefficient germs, not
arbitrary assignments to principal classes. -/
theorem sliceSymbol_generator (j : ↥G.regularSet) (k : G.Index) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k) (q : ℕ)
    (a : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) {x}) :
    G.sliceSymbol j x hx.1 q
      (Graded.generator _ (G.definingGerm (Sum.inr j) x
        ⟨hx.1.1, (G.testing_point_domains j k hx).1⟩) q (Ideal.Quotient.mk _ a)) =
      holomorphicValue 𝓘(ℂ, ℂ × ℂ) x (by simp) a := by
  change Transverse.germCoefficient (G.slicePointPullback j x hx.1
    (a * (G.definingGerm (Sum.inr j) x ⟨hx.1.1, (G.testing_point_domains j k hx).1⟩ :
      HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) {x}) ^ q)) q = _
  rw [map_mul, map_pow, G.slicePointPullback_definingGerm j k x hx]
  have he := Transverse.coefficient_mul_coordinate_pow (G.slicePointPullback j x hx.1 a) q 0
  simpa only [zero_add, Transverse.germCoefficient_zero, slicePointPullback,
    Transverse.pointPullback_value] using he

def reducedPointValue (x : X) (hx : x ∈ C) :
    Conormal.PointRing (E := ℂ × ℂ) C ⟨x, hx⟩ →+* ℂ :=
  Ideal.Quotient.lift _ (holomorphicValue 𝓘(ℂ, ℂ × ℂ) x (by simp))
    (fun f hf => (mem_holomorphicVanishingIdeal 𝓘(ℂ, ℂ × ℂ) f).mp
      (centerStalkIdeal_le_maximal 𝓘(ℂ, ℂ × ℂ) C x hx hf) x (by simp))

/-- The full commutative comparison: first take the actual ambient graded
coordinate in the specified frame, then evaluate; or first restrict to the
original transverse chart, then take the actual Taylor coefficient. -/
theorem sliceSymbol_eq_frameValue
    (j : ↥G.regularSet) (k : G.Index) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k) (q : ℕ)
    (z : GradedGerm.Point (E := ℂ × ℂ) C q ⟨x, hx.1.1⟩) :
    G.sliceSymbol j x hx.1 q z = reducedPointValue x hx.1.1
      ((G.gradedFrame (Sum.inr j) x ⟨hx.1.1, (G.testing_point_domains j k hx).1⟩ q).symm z) := by
  obtain ⟨c, rfl⟩ := (G.gradedFrame (Sum.inr j) x
    ⟨hx.1.1, (G.testing_point_domains j k hx).1⟩ q).surjective z
  rw [LinearEquiv.symm_apply_apply]
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact G.sliceSymbol_generator j k x hx q a

/-- Restrict the actual coherent principal section, point by point. -/
theorem coherent_principal_slice (j : ↥G.regularSet) (k : G.Index) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k) (q : ℕ)
    (T : Λ → Λ → X → ℂ)
    (f : coherentOrderVectors (I := 𝓘(ℂ, ℂ × ℂ)) (ι := Fin 1)
      (centerOpen C (G.domain (Sum.inr j)) (G.isOpen (Sum.inr j)) ⊓
        centerOpen C (G.domain k) (G.isOpen k)) q) :
    (fun i : Fin 1 => Transverse.homogeneousPolynomial q
      (G.sliceSymbol j x hx.1 q
        ((GradedGerm.principalSection C q _ f).val
          ⟨⟨x, hx.1.1⟩, G.testing_point_domains j k hx⟩)) i) =
      normalPrincipalPolynomial (Transverse.finiteTaylor q)
        (fun i => G.slicePointPullback j x hx.1
          (regionVectorToOverlap G.domain G.isOpen (G.matrixTransition T) (Sum.inr j) k f.val i
            ⟨x, hx.1.1, G.testing_point_domains j k hx⟩)) := by
  rw [Transverse.normalPrincipal_eq]
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

end
end Ueda.Geometry.FramedMixedCover
