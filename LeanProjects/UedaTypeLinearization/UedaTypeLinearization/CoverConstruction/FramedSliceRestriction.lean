module

public import UedaTypeLinearization.CoverConstruction.TaylorGermRemainder

/-! Actual restriction of the fixed overlap ring, first by evaluation at
the specified center point and then by holomorphic transverse pullback.
The original coordinates and the prescribed transition are preserved. -/

@[expose] public section
open Set Metric Filter
open scoped Topology Manifold ContDiff BigOperators
namespace Ueda.Geometry.FramedMixedCover
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K} (G : FramedMixedCover A)

def slicePointPullback (j : ↥G.regularSet) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j)) :
    HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) →+* Transverse.LocalRing :=
  Transverse.pointPullback 𝓘(ℂ, ℂ × ℂ) (G.transverseSlice j x)
    (G.transverseSlice_zero j hx) (Transverse.slice_holomorphicAt_zero _ hx.2)

def sliceSection (j : ↥G.regularSet) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j)) (W : Set X) (hxW : x ∈ W) :
    HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) W →+* Transverse.LocalRing :=
  (G.slicePointPullback j x hx).comp (sectionPointRestriction 𝓘(ℂ, ℂ × ℂ) W x hxW)

theorem sliceSection_representative (j : ↥G.regularSet) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j)) (W : Set X) (hxW : x ∈ W)
    (f : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) W) (g : X → ℂ)
    (hg : (g : Germ (𝓝ˢ W) ℂ) = f.val) :
    (G.sliceSection j x hx W hxW f).val = (g ∘ G.transverseSlice j x : Germ (𝓝ˢ ({0} : Set ℂ)) ℂ) := by
  change Transverse.functionPullback _ _ _ _ (restrictFunctionGerm _ f.val) = _
  rw [← hg]
  rfl

theorem sliceSection_coefficient (j : ↥G.regularSet) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j)) (W : Set X) (hxW : x ∈ W)
    (f : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) W) (g : X → ℂ)
    (hg : (g : Germ (𝓝ˢ W) ℂ) = f.val) (n : ℕ) :
    Transverse.germCoefficient (G.sliceSection j x hx W hxW f) n = G.transverseCoefficient j x g n := by
  unfold Transverse.germCoefficient
  rw [G.sliceSection_representative j x hx W hxW f g hg]
  rfl

@[simp] theorem sliceSection_scalar (j : ↥G.regularSet) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j)) (W : Set X) (hxW : x ∈ W) (a : ℂ) :
    G.sliceSection j x hx W hxW (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) W a) =
      Transverse.scalar a := rfl

def definingSection (k : G.Index) : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) (G.domain k) :=
  HolomorphicAlong.ofFun 𝓘(ℂ, ℂ × ℂ) (G.func k)
    (contMDiffOn_near_subset _ (G.isOpen k) subset_rfl _ (G.holomorphic k))

theorem definingSection_eq_tuple (T : Λ → Λ → X → ℂ) (k : G.Index) (i : Fin 1) :
    sectionPolynomialSystem C G.domain G.isOpen (G.matrixTransition T)
      G.tuple G.tuple_holomorphic k i = G.definingSection k := by
  apply Subtype.ext
  rfl

theorem sliceSection_source (j : ↥G.regularSet) (k : G.Index) {x : X}
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k) :
    G.sliceSection j x hx.1 (G.domain (Sum.inr j)) (G.testing_point_domains j k hx).1
      (G.definingSection (Sum.inr j)) = Transverse.coordinate := by
  apply Subtype.ext
  rw [G.sliceSection_representative j x hx.1 _ _ _ (G.func (Sum.inr j)) rfl]
  apply Germ.coe_eq.mpr
  simp only [nhdsSet_singleton]
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self G.eta_pos)] with w hw
  exact G.transverseSlice_source j k hx (ball_subset_closedBall hw)

def originalTaylorModel (N : ℕ) (j : ↥G.regularSet) (k : G.Index) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k) :
    OriginalRegularTaylorModel (ι := Fin 1) N where
  Ring := Transverse.LocalRing
  ring := inferInstance
  scalar := Transverse.scalar
  ideal := Transverse.ideal
  source := fun _ => Transverse.coordinate
  target := fun _ => G.sliceSection j x hx.1 (G.domain k) (G.testing_point_domains j k hx).2
    (G.definingSection k)
  taylor := Transverse.finiteTaylor N

def actualSliceRestriction (T : Λ → Λ → X → ℂ) (N : ℕ)
    (j : ↥G.regularSet) (k : G.Index) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    (U : Matrix.unitaryGroup (Fin 1) ℂ)
    (hU : U.val 0 0 = T (G.source (Sum.inr j)) (G.source k) x) :
    RegularSliceRestriction
      (fixedSectionStalkCover 𝓘(ℂ, ℂ × ℂ) C G.domain G.isOpen (G.matrixTransition T))
      (Sum.inr j) k
      (sectionPolynomialSystem C G.domain G.isOpen (G.matrixTransition T) G.tuple G.tuple_holomorphic)
      (G.originalTaylorModel N j k x hx) U where
  restrict := (G.slicePointPullback j x hx.1).comp
    (Pi.evalRingHom _ (⟨x, hx.1.1, G.testing_point_domains j k hx⟩ :
      StalkOverlapPoints C G.domain (Sum.inr j) k))
  ideal_mem f hf := Transverse.pointPullback_mem _ _ _ _ hx.1.1 _
    (hf ⟨x, hx.1.1, G.testing_point_domains j k hx⟩)
  original_source i := by
    rw [G.definingSection_eq_tuple]
    exact G.sliceSection_source j k hx
  original_target i := by
    rw [G.definingSection_eq_tuple]
    rfl
  transition := by
    ext i l
    have hi : i = 0 := Subsingleton.elim _ _
    have hl : l = 0 := Subsingleton.elim _ _
    subst i; subst l
    change Transverse.scalar (T _ _ x) = Transverse.scalar (U.val 0 0)
    rw [hU]

@[simp] theorem actualSliceRestriction_left (T : Λ → Λ → X → ℂ) (N : ℕ)
    (j : ↥G.regularSet) (k : G.Index) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    (U : Matrix.unitaryGroup (Fin 1) ℂ) (hU : U.val 0 0 = T (G.source (Sum.inr j)) (G.source k) x)
    (f : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) (G.domain (Sum.inr j))) :
    (G.actualSliceRestriction T N j k x hx U hU).left f =
      G.sliceSection j x hx.1 _ (G.testing_point_domains j k hx).1 f := rfl

@[simp] theorem actualSliceRestriction_right (T : Λ → Λ → X → ℂ) (N : ℕ)
    (j : ↥G.regularSet) (k : G.Index) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    (U : Matrix.unitaryGroup (Fin 1) ℂ) (hU : U.val 0 0 = T (G.source (Sum.inr j)) (G.source k) x)
    (f : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) (G.domain k)) :
    (G.actualSliceRestriction T N j k x hx U hU).right f =
      G.sliceSection j x hx.1 _ (G.testing_point_domains j k hx).2 f := rfl

end
end Ueda.Geometry.FramedMixedCover
