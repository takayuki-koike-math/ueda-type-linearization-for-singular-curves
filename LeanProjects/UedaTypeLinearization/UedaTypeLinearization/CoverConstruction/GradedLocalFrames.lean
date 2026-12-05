module

public import UedaTypeLinearization.CoverConstruction.ReducedScalarFunctions

/-! The specified principal generator trivializes the ACTUAL graded
module on every relative open in its chart, not only point by point.
Local holomorphic divisibility proves regularity of the inverse. -/

@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.GradedGerm
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

theorem coherent_local_function {Z : Set X} {U : Opens Z}
    (f : RegionStalkFamily 𝓘(ℂ, E) Z U) (hf : StalkFamilyCoherent 𝓘(ℂ, E) Z U f) (p : U) :
    ∃ (B : Set X) (hB : IsOpen B) (_ : (p.val : X) ∈ B) (a : X → ℂ)
      (ha : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ a B),
      ∀ r : U, ∀ hr : (r.val : X) ∈ B,
        f r = Main.scalarPointGerm B hB a ha r.val hr := by
  obtain ⟨B, hB, hp, g, hg⟩ := hf p
  obtain ⟨a, hrep, ha⟩ := g.property
  have hhol : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ a B := fun x hx =>
    (mem_of_mem_nhds (ha.filter_mono (nhds_le_nhdsSet hx))).contMDiffWithinAt
  refine ⟨B, hB, hp, a, hhol, ?_⟩
  intro r hr
  rw [hg r hr]
  apply Subtype.ext
  change restrictFunctionGerm _ g.val = _
  rw [← hrep]
  rfl

/-- Ordinary local principal-ideal data, with a specified generator and
its proved cancellation law. There is no sheaf trivialization input. -/
structure Generator (Z : Set X) where
  domain : Set X
  isOpen : IsOpen domain
  func : X → ℂ
  holomorphic : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ func domain
  vanishes : ∀ x ∈ Z ∩ domain, func x = 0
  generates : ∀ x (hx : x ∈ Z ∩ domain),
    Ideal.span {Main.scalarPointGerm domain isOpen func holomorphic x hx.2} =
      centerStalkIdeal 𝓘(ℂ, E) Z x
  cancel : ∀ x (hx : x ∈ Z ∩ domain), Function.Injective
    (fun a : HolomorphicAlong 𝓘(ℂ, E) {x} =>
      a * Main.scalarPointGerm domain isOpen func holomorphic x hx.2)

namespace Generator
variable {Z : Set X} (D : Generator (E := E) Z)

def region : Opens Z := centerOpen Z D.domain D.isOpen

def germ (p : Z) (hp : p ∈ D.region) : centerStalkIdeal 𝓘(ℂ, E) Z p :=
  ⟨Main.scalarPointGerm D.domain D.isOpen D.func D.holomorphic p hp,
    scalarPointGerm_mem_center_of_vanishing Z D.domain D.isOpen D.func D.holomorphic
      D.vanishes p ⟨p.property, hp⟩⟩

def frame (q : ℕ) (p : Z) (hp : p ∈ D.region) :
    Conormal.PointRing (E := E) Z p ≃ₗ[Conormal.PointRing (E := E) Z p] Point (E := E) Z q p :=
  Graded.generatorReducedEquiv _ (D.germ p hp)
    (D.generates p ⟨p.property, hp⟩) (D.cancel p ⟨p.property, hp⟩) q

def basisOrders (q : ℕ) (U : Opens Z) (hU : U ≤ D.region) : Orders (E := E) Z q U :=
  ⟨fun _ p => (D.germ p.val (hU p.property) : HolomorphicAlong 𝓘(ℂ, E) {(p.val : X)}) ^ q,
    fun _ p => ⟨D.domain, D.isOpen, hU p.property,
      HolomorphicAlong.ofFun 𝓘(ℂ, E) (fun x => D.func x ^ q)
        (contMDiffOn_near_subset _ D.isOpen subset_rfl _ (D.holomorphic.pow q)),
      fun _ _ => rfl⟩,
    fun _ p => Ideal.pow_mem_pow (D.germ p.val (hU p.property)).property q⟩

def basisSection (q : ℕ) (U : Opens Z) (hU : U ≤ D.region) : Section (E := E) Z q U :=
  principalSection Z q U (D.basisOrders q U hU)

theorem frame_one (q : ℕ) (U : Opens Z) (hU : U ≤ D.region) (p : U) :
    D.frame q p.val (hU p.property) 1 = (D.basisSection q U hU).val p := by
  change Graded.generator _ (D.germ p.val (hU p.property)) q 1 = _
  rw [← map_one (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, E) Z (p.val : X)))]
  change Graded.mk _ q ⟨1 * _, _⟩ = Graded.mk _ q ⟨_, _⟩
  congr 1
  exact Subtype.ext (one_mul _)

def forward (q : ℕ) (U : Opens Z) (hU : U ≤ D.region) :
    Conormal.ScalarSection (E := E) Z U →ₗ[Conormal.ScalarSection (E := E) Z U]
      Section (E := E) Z q U where
  toFun a := a • D.basisSection q U hU
  map_add' a b := add_smul a b _
  map_smul' a b := smul_assoc a b _

theorem forward_at (q : ℕ) (U : Opens Z) (hU : U ≤ D.region)
    (a : Conormal.ScalarSection (E := E) Z U) (p : U) :
    (D.forward q U hU a).val p = D.frame q p.val (hU p.property) (a.val p) := by
  change a.val p • (D.basisSection q U hU).val p = _
  rw [← D.frame_one q U hU p, ← map_smul]
  simp only [smul_eq_mul, mul_one]

/-- Division of locally represented ideal-power germs gives a locally
represented REDUCED coefficient. No pointwise-to-holomorphic axiom. -/
theorem inverse_local (q : ℕ) (U : Opens Z) (hU : U ≤ D.region)
    (s : Section (E := E) Z q U) :
    (Conormal.scalarLocal (E := E) Z).pred
      (fun p : U => (D.frame q p.val (hU p.property)).symm (s.val p)) := by
  intro p
  obtain ⟨T, hpT, i, f, hf⟩ := s.property p
  obtain ⟨B, hB, hpB, b, hb, he⟩ := coherent_local_function (f.val 0) (f.property.1 0) ⟨p.val, hpT⟩
  let V := B ∩ D.domain
  have hV : IsOpen V := hB.inter D.isOpen
  have hpV : (p.val : X) ∈ V := ⟨hpB, hU p.property⟩
  have hgen : Ideal.span {(Main.scalarPointGerm V hV D.func
      (D.holomorphic.mono inter_subset_right) p.val hpV)} =
      centerStalkIdeal 𝓘(ℂ, E) Z (p.val : X) := D.generates p.val ⟨p.val.property, hpV.2⟩
  have hmem : Main.scalarPointGerm V hV b (hb.mono inter_subset_left) p.val hpV ∈
      centerStalkIdeal 𝓘(ℂ, E) Z (p.val : X) ^ q := by
    change Main.scalarPointGerm B hB b hb p.val hpB ∈ _
    rw [← he ⟨p.val, hpT⟩ hpB]
    exact f.property.2 0 ⟨p.val, hpT⟩
  obtain ⟨W, a, hW, hpW, hWV, ha, hfactor⟩ :=
    exists_local_factor_of_center_power Z V hV D.func b
      (D.holomorphic.mono inter_subset_right) (hb.mono inter_subset_left) p.val hpV hgen q hmem
  let N := T ⊓ centerOpen Z W hW
  let A : Conormal.ScalarRepresentative (E := E) Z N := {
    domain := W, isOpen := hW, contains := fun r => r.property.2, func := a, holomorphic := ha }
  refine ⟨N, ⟨hpT, hpW⟩, homOfLE (inf_le_left.trans i.le), A, ?_⟩
  funext r
  change A.value r = (D.frame q r.val (hU (i.le r.property.1))).symm
    (s.val ⟨r.val, i.le r.property.1⟩)
  apply (LinearEquiv.eq_symm_apply _).mpr
  apply Eq.trans ?_ (congrFun hf ⟨r.val, r.property.1⟩)
  change Graded.mk _ q ⟨_, _⟩ = Graded.mk _ q ⟨_, _⟩
  congr 1
  apply Subtype.ext
  dsimp only
  rw [he ⟨r.val, r.property.1⟩ (hWV r.property.2).1]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  change ∀ᶠ x in 𝓝ˢ ({(r.val : X)} : Set X), a x * D.func x ^ q = b x
  rw [nhdsSet_singleton]
  filter_upwards [hW.mem_nhds r.property.2] with x hx
  simpa only [mul_comm] using (hfactor hx).symm

def coordinates (q : ℕ) (U : Opens Z) (hU : U ≤ D.region) :
    Section (E := E) Z q U →ₗ[Conormal.ScalarSection (E := E) Z U]
      Conormal.ScalarSection (E := E) Z U where
  toFun s := ⟨fun p => (D.frame q p.val (hU p.property)).symm (s.val p), D.inverse_local q U hU s⟩
  map_add' a b := by apply Subtype.ext; funext p; exact map_add _ _ _
  map_smul' a b := by
    apply Subtype.ext; funext p
    exact (D.frame q p.val (hU p.property)).symm.map_smul (a.val p) (b.val p)

def sectionFrame (q : ℕ) (U : Opens Z) (hU : U ≤ D.region) :
    Conormal.ScalarSection (E := E) Z U ≃ₗ[Conormal.ScalarSection (E := E) Z U]
      Section (E := E) Z q U where
  toFun := D.forward q U hU
  invFun := D.coordinates q U hU
  left_inv a := by
    apply Subtype.ext; funext p
    change (D.frame q p.val (hU p.property)).symm ((D.forward q U hU a).val p) = _
    rw [D.forward_at, LinearEquiv.symm_apply_apply]
  right_inv s := by
    apply Subtype.ext; funext p
    rw [D.forward_at]
    exact LinearEquiv.apply_symm_apply _ _
  map_add' := (D.forward q U hU).map_add
  map_smul' := (D.forward q U hU).map_smul'

theorem coordinates_restrict (q : ℕ) {U V : Opens Z} (hV : V ≤ D.region) (h : U ≤ V)
    (s : Section (E := E) Z q V) :
    D.coordinates q U (h.trans hV) (restriction Z q (homOfLE h) s) =
      Conormal.scalarRestriction Z (homOfLE h) (D.coordinates q V hV s) := rfl

theorem sectionFrame_restrict (q : ℕ) {U V : Opens Z} (hV : V ≤ D.region) (h : U ≤ V)
    (a : Conormal.ScalarSection (E := E) Z V) :
    D.sectionFrame q U (h.trans hV) (Conormal.scalarRestriction Z (homOfLE h) a) =
      restriction Z q (homOfLE h) (D.sectionFrame q V hV a) := rfl

end Generator
end
end Ueda.GradedGerm

namespace Ueda.Geometry.FramedMixedCover
noncomputable section
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K} (G : FramedMixedCover A)

def gradedGenerator (i : G.Index) : GradedGerm.Generator (E := ℂ × ℂ) C where
  domain := G.domain i
  isOpen := G.isOpen i
  func := G.func i
  holomorphic := G.holomorphic i
  vanishes x hx := (G.zero_iff i x hx.2).mpr hx.1
  generates := G.generates i
  cancel := G.definingGerm_cancel i

theorem gradedGenerator_frame (i : G.Index) (q : ℕ) (x : C)
    (hx : x ∈ (G.gradedGenerator i).region) :
    (G.gradedGenerator i).frame q x hx = G.gradedReducedFrame i x ⟨x.property, hx⟩ q := rfl

end
end Ueda.Geometry.FramedMixedCover
