module

public import UedaTypeLinearization.CoverConstruction.ConormalLocalAgreement
public import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# The sheaf of locally represented conormal classes on the centre

The fibres are the actual modules I_p/I_p² of holomorphic point germs.
The prelocal predicate is the image of actual ambient holomorphic
functions vanishing on the centre. Its sheafification is a genuine
mathlib sheaf on the subspace C, not an arbitrary family of point frames.
No generation or frame-lifting conclusion is part of this predicate.
-/

@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Conormal
noncomputable section

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

abbrev PointModule (Z : Set X) (p : Z) := (centerStalkIdeal 𝓘(ℂ, E) Z (p : X)).Cotangent

/-- The relative open set cut out by an ambient open set. -/
def centerOpen (Z V : Set X) (hV : IsOpen V) : Opens Z :=
  ⟨Subtype.val ⁻¹' V, hV.preimage continuous_subtypeVal⟩

/-- An actual function in the defining ideal on an ambient neighbourhood
of a relative open set. It need not generate any ideal. -/
structure Representative (Z : Set X) (U : Opens Z) where
  domain : Set X
  isOpen : IsOpen domain
  contains : ∀ p : U, (p.val : X) ∈ domain
  func : X → ℂ
  holomorphic : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ func domain
  vanishes : ∀ q ∈ Z ∩ domain, func q = 0

namespace Representative
variable {Z : Set X} {U V : Opens Z}

def value (A : Representative (E := E) Z U) (p : U) : PointModule (E := E) Z p.val :=
  conormalClassOfFunction Z A.domain A.isOpen A.func A.holomorphic A.vanishes p.val
    ⟨p.val.property, A.contains p⟩

def restrict (A : Representative (E := E) Z V) (i : U ⟶ V) : Representative (E := E) Z U where
  domain := A.domain
  isOpen := A.isOpen
  contains p := A.contains ⟨p.val, i.le p.property⟩
  func := A.func
  holomorphic := A.holomorphic
  vanishes := A.vanishes

theorem value_eq_iff (A B : Representative (E := E) Z U) (p : U) :
    A.value p = B.value p ↔
      Main.scalarPointGerm A.domain A.isOpen A.func A.holomorphic p.val (A.contains p) -
        Main.scalarPointGerm B.domain B.isOpen B.func B.holomorphic p.val (B.contains p) ∈
          centerStalkIdeal 𝓘(ℂ, E) Z (p.val : X) ^ 2 :=
  (centerStalkIdeal 𝓘(ℂ, E) Z (p.val : X)).toCotangent_eq

end Representative

def representedPrelocal (Z : Set X) :
    TopCat.PrelocalPredicate (X := TopCat.of Z) (PointModule (E := E) Z) where
  pred {U} s := ∃ A : Representative (E := E) Z U, A.value = s
  res i s h := by
    obtain ⟨A, rfl⟩ := h
    exact ⟨A.restrict i, rfl⟩

def representedLocal (Z : Set X) :
    TopCat.LocalPredicate (X := TopCat.of Z) (PointModule (E := E) Z) :=
  (representedPrelocal (E := E) Z).sheafify

/-- The underlying sheaf of conormal sections, with unique gluing proved
by mathlib from the actual local representation predicate. -/
def sheaf (Z : Set X) : TopCat.Sheaf (Type _) (TopCat.of Z) :=
  TopCat.subsheafToTypes (representedLocal (E := E) Z)

abbrev Section (Z : Set X) (U : Opens Z) := (sheaf (E := E) Z).obj.obj (op U)

def Representative.toSection {Z : Set X} {U : Opens Z}
    (A : Representative (E := E) Z U) : Section (E := E) Z U :=
  ⟨A.value, TopCat.PrelocalPredicate.sheafifyOf (P := representedPrelocal (E := E) Z) ⟨A, rfl⟩⟩

/-- A function inducing an entire section near a point, including an
ambient neighbourhood whose trace lies in the section's original domain. -/
structure NearRepresentative {Z : Set X} {U : Opens Z}
    (s : Section (E := E) Z U) (p : U) where
  domain : Set X
  isOpen : IsOpen domain
  point_mem : (p.val : X) ∈ domain
  trace_subset : ∀ q (hq : q ∈ Z ∩ domain), (⟨q, hq.1⟩ : Z) ∈ U
  func : X → ℂ
  holomorphic : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ func domain
  vanishes : ∀ q ∈ Z ∩ domain, func q = 0
  represents : ∀ q (hq : q ∈ Z ∩ domain),
    conormalClassOfFunction Z domain isOpen func holomorphic vanishes q hq =
      s.val ⟨⟨q, hq.1⟩, trace_subset q hq⟩

/-- Sheaf-local representation produces an actual ambient representative.
This is where relative opens on C are converted to ambient open sets. -/
theorem Section.exists_nearRepresentative {Z : Set X} {U : Opens Z}
    (s : Section (E := E) Z U) (p : U) : Nonempty (NearRepresentative s p) := by
  obtain ⟨T, hpT, i, A, hA⟩ := s.property p
  obtain ⟨W, hW, hTW⟩ := isOpen_induced_iff.mp T.isOpen
  have hpW : (p.val : X) ∈ W := by
    change p.val ∈ Subtype.val ⁻¹' W
    rw [hTW]
    exact hpT
  have htrace : ∀ q (hq : q ∈ Z ∩ (W ∩ A.domain)), (⟨q, hq.1⟩ : Z) ∈ T := by
    intro q hq
    rcases hq with ⟨hqZ, hqW, _hqA⟩
    change (⟨q, hqZ⟩ : Z) ∈ (T : Set Z)
    rw [← hTW]
    exact hqW
  refine ⟨{
    domain := W ∩ A.domain
    isOpen := hW.inter A.isOpen
    point_mem := ⟨hpW, A.contains ⟨p.val, hpT⟩⟩
    trace_subset := fun q hq => i.le (htrace q hq)
    func := A.func
    holomorphic := A.holomorphic.mono inter_subset_right
    vanishes := fun q hq => A.vanishes q ⟨hq.1, hq.2.2⟩
    represents := ?_
  }⟩
  intro q hq
  exact congrFun hA ⟨⟨q, hq.1⟩, htrace q hq⟩

/-- A holomorphic frame is a section of this actual sheaf whose values
are bases over the actual centre local rings. It contains no chosen
ambient generator, no unit multiplier, and no prepared-cover data. -/
structure Frame (Z : Set X) (U : Opens Z) where
  section_ : Section (E := E) Z U
  atPoint : ∀ p : U, ConormalFrame (centerStalkIdeal 𝓘(ℂ, E) Z (p.val : X))
  basis : ∀ p : U, section_.val p = atPoint p 1

/-- A regular local defining generator supplies a frame of the sheaf,
not only independent bases of its point modules. -/
def Frame.ofRegularRepresentative {Z : Set X} {U : Opens Z}
    (A : Representative (E := E) Z U)
    (hgen : ∀ p : U, Ideal.span
      {Main.scalarPointGerm A.domain A.isOpen A.func A.holomorphic p.val (A.contains p)} =
        centerStalkIdeal 𝓘(ℂ, E) Z (p.val : X))
    (hcancel : ∀ p : U, Function.Injective (fun a : HolomorphicAlong 𝓘(ℂ, E) {(p.val : X)} =>
      a * Main.scalarPointGerm A.domain A.isOpen A.func A.holomorphic p.val (A.contains p))) :
    Frame (E := E) Z U where
  section_ := A.toSection
  atPoint p := conormalFrameOfRegularGenerator (centerStalkIdeal 𝓘(ℂ, E) Z (p.val : X))
    ⟨_, scalarPointGerm_mem_center_of_vanishing Z A.domain A.isOpen A.func A.holomorphic
      A.vanishes p.val ⟨p.val.property, A.contains p⟩⟩ (hgen p) (hcancel p)
  basis p := (conormalFrameOfRegularGenerator_one _ _ (hgen p) (hcancel p)).symm

def Frame.restrict {Z : Set X} {U V : Opens Z} (F : Frame (E := E) Z V) (i : U ⟶ V) :
    Frame (E := E) Z U where
  section_ := ⟨fun p => F.section_.val ⟨p.val, i.le p.property⟩,
    (representedLocal (E := E) Z).res i F.section_.val F.section_.property⟩
  atPoint p := F.atPoint ⟨p.val, i.le p.property⟩
  basis p := F.basis ⟨p.val, i.le p.property⟩

end
end Ueda.Conormal
