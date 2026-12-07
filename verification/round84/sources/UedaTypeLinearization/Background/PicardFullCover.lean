module
public import UedaTypeLinearization.Background.CompactCurveMetricFromTriangulation
public import UedaTypeLinearization.Ordinary.UnitaryPicardGeometry
public import UedaTypeLinearization.Ordinary.UnitaryRefinements

/-! A single finite star cover represents every actual unitary Picard
class. The change of cover is the previously constructed local-gauge
comparison, and its Picard compatibility follows from actual sheaf
refinement. No presentation or metric theorem is assumed here. -/
@[expose] public section
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Ueda.Ordinary
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] {C : Set X}

namespace FlatOpenCover
variable (A B : FlatOpenCover C)

theorem center_isOpen (a : A.Index) : IsOpen (A.center C a) :=
  (A.isOpen a).preimage continuous_subtypeVal

theorem center_covers (x : C) : ∃ a, x ∈ A.center C a := by
  obtain ⟨a,ha⟩ := mem_iUnion.mp (A.covers x.property)
  exact ⟨a,ha⟩

def common : FlatOpenCover C where
  Index := B.Index × A.Index
  domain i := B.domain i.1 ∩ A.domain i.2
  isOpen i := (B.isOpen i.1).inter (A.isOpen i.2)
  covers x hx := by
    obtain ⟨a,ha⟩ := mem_iUnion.mp (A.covers hx)
    obtain ⟨b,hb⟩ := mem_iUnion.mp (B.covers hx)
    exact mem_iUnion.mpr ⟨(b,a),hb,ha⟩

end FlatOpenCover

namespace PicardTheory
variable (P : PicardTheory C)

theorem toUnitary_refinement {J K : Type} (V : J → Set X) (hV : ∀ j, IsOpen (V j))
    (hcV : C ⊆ ⋃ j, V j) (W : K → Set X) (hW : ∀ k, IsOpen (W k))
    (hcW : C ⊆ ⋃ k, W k) (f : K → J) (hf : ∀ k, W k ⊆ V (f k))
    (q : Flat.Class (fun j => (Subtype.val : C → X) ⁻¹' V j)) :
    P.toUnitary W hW hcW ((centerRefinement V W f hf).pullClass _ _ q) =
      P.toUnitary V hV hcV q := by
  induction q using QuotientGroup.induction_on with
  | H t =>
    apply Subtype.ext
    exact P.flat_refinement V hV hcV W hW hcW f hf t

variable [LocallyPathConnectedSpace C] (A B : FlatOpenCover C)
  (hB : ∀ b, SimplyConnectedSpace (B.center C b))

def coverComparison : Flat.Class (A.center C) →* Flat.Class (B.center C) :=
  Flat.compareClass (A.center C) (B.center C) A.center_isOpen B.center_isOpen
    A.center_covers B.center_covers
    (Flat.exists_localGauges_of_simplyConnected _ _ A.center_covers A.center_isOpen B.center_isOpen hB)

theorem coverComparison_continuous :
    letI := Flat.classTopology (A.center C)
    letI := Flat.classTopology (B.center C)
    Continuous (coverComparison A B hB) :=
  Flat.compareClass_continuous _ _ A.center_isOpen B.center_isOpen
    A.center_covers B.center_covers _

theorem toUnitary_coverComparison (q : Flat.Class (A.center C)) :
    P.toUnitary B.domain B.isOpen B.covers (coverComparison A B hB q) =
      P.toUnitary A.domain A.isOpen A.covers q := by
  let D := A.common B
  have he := Flat.compareClass_equation (A.center C) (B.center C)
    A.center_isOpen B.center_isOpen A.center_covers B.center_covers
    (Flat.exists_localGauges_of_simplyConnected _ _ A.center_covers A.center_isOpen B.center_isOpen hB) q
  have hh := congrArg (P.toUnitary D.domain D.isOpen D.covers) he
  exact (P.toUnitary_refinement B.domain B.isOpen B.covers D.domain D.isOpen D.covers
    Prod.fst (fun _ _ h => h.1) _).symm.trans
      (hh.trans (P.toUnitary_refinement A.domain A.isOpen A.covers D.domain D.isOpen D.covers
        Prod.snd (fun _ _ h => h.2) q))

include hB in
theorem toUnitary_surjective_of_simplyConnected :
    Function.Surjective (P.toUnitary B.domain B.isOpen B.covers) := by
  intro L
  obtain ⟨J,V,hV,M,T,hT⟩ := (P.unitary_iff_presentation L.val).mp L.property
  let A : FlatOpenCover C := ⟨J,V,hV,T.covers⟩
  refine ⟨coverComparison A B hB (Flat.classOf _ T.transition), ?_⟩
  rw [P.toUnitary_coverComparison A B hB]
  apply Subtype.ext
  exact (P.flat_represents J V hV M T).trans hT

end PicardTheory

namespace TriangulatedPicard
variable (T : Ueda.Topology.FiniteTriangulation C)

theorem exists_ambient_stars : ∃ V : Fin T.vertices → Set X,
    (∀ j, IsOpen (V j)) ∧ ∀ j, (Subtype.val : C → X) ⁻¹' V j = T.star j := by
  have he (j : Fin T.vertices) : ∃ V : Set X, IsOpen V ∧
      (Subtype.val : C → X) ⁻¹' V = T.star j :=
    isOpen_induced_iff.mp (T.star_isOpen j)
  choose V hV he using he
  exact ⟨V,hV,he⟩

def domain : Fin T.vertices → Set X := (exists_ambient_stars T).choose

theorem domain_isOpen (j : Fin T.vertices) : IsOpen (domain T j) :=
  (exists_ambient_stars T).choose_spec.1 j

theorem center_eq_star (j : Fin T.vertices) :
    (Subtype.val : C → X) ⁻¹' domain T j = T.star j :=
  (exists_ambient_stars T).choose_spec.2 j

def cover : FlatOpenCover C where
  Index := Fin T.vertices
  domain := domain T
  isOpen := domain_isOpen T
  covers x hx := by
    obtain ⟨j,hj⟩ := T.stars_cover ⟨x,hx⟩
    exact mem_iUnion.mpr ⟨j, show (⟨x,hx⟩ : C) ∈ (Subtype.val : C → X) ⁻¹' domain T j from
      (center_eq_star T j).symm ▸ hj⟩

instance : Fintype (cover T).Index := inferInstanceAs (Fintype (Fin T.vertices))

theorem center_simplyConnected (j : (cover T).Index) :
    SimplyConnectedSpace ((cover T).center C j) := by
  change SimplyConnectedSpace ((Subtype.val : C → X) ⁻¹' domain T j)
  rw [center_eq_star T j]
  exact T.star_simplyConnected j

theorem onto [LocallyPathConnectedSpace C] (P : PicardTheory C) :
    Function.Surjective (P.toUnitary (cover T).domain (cover T).isOpen (cover T).covers) :=
  P.toUnitary_surjective_of_simplyConnected (cover T) (center_simplyConnected T)

end TriangulatedPicard
end
end Ueda.Ordinary
