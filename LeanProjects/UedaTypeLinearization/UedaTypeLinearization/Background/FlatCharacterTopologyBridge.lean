module
public import UedaTypeLinearization.Background.FlatClassCompactTopology
public import UedaTypeLinearization.Background.FiniteCharacterEmbedding

/-! A continuous holonomy map with the usual gauge kernel identifies
the actual Cech quotient topology with the topology on its character
image. The holonomy construction itself is deliberately not assumed
to have been supplied by triangulation in this module. -/
@[expose] public section
open Set Topology
namespace Ueda.Flat
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {Z J A : Type} [TopologicalSpace Z] [Group A] [TopologicalSpace A]
variable (V : J → Set Z)

def classCharacterMap (φ : Cocycle V →* PontryaginDual A)
    (hφ : gaugeSubgroup V ≤ φ.ker) : Class V →* PontryaginDual A :=
  QuotientGroup.lift (gaugeSubgroup V) φ hφ

theorem classCharacterMap_continuous (φ : Cocycle V →* PontryaginDual A)
    (hφ : gaugeSubgroup V ≤ φ.ker)
    (hc : @Continuous _ _ (cocycleTopology V) inferInstance φ) :
    @Continuous _ _ (classTopology V) inferInstance (classCharacterMap V φ hφ) := by
  apply continuous_coinduced_dom.mpr
  exact hc

theorem classCharacterMap_injective (φ : Cocycle V →* PontryaginDual A)
    (hφ : φ.ker = gaugeSubgroup V) :
    Function.Injective (classCharacterMap V φ hφ.ge) := by
  have hker : ∀ q, classCharacterMap V φ hφ.ge q = 1 → q = 1 := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H t =>
      intro ht
      apply (QuotientGroup.eq_one_iff t).mpr
      rw [← hφ]
      exact ht
  intro q r h
  apply div_eq_one.mp
  apply hker
  rw [map_div, h, div_self']

theorem classCharacterMap_isClosedEmbedding [LocallyConnectedSpace Z]
    (hV : ∀ j, IsOpen (V j)) (φ : Cocycle V →* PontryaginDual A)
    (hφ : φ.ker = gaugeSubgroup V)
    (hc : @Continuous _ _ (cocycleTopology V) inferInstance φ) :
    letI := classTopology V
    IsClosedEmbedding (classCharacterMap V φ hφ.ge) := by
  letI := classTopology V
  letI := class_compactSpace V hV
  exact (classCharacterMap_continuous V φ hφ.ge hc).isClosedEmbedding
    (classCharacterMap_injective V φ hφ)

/-- With a finitely generated character source, the same actual quotient
embeds as a closed subgroup of a finite torus. -/
theorem class_finiteTorus_embedding [LocallyConnectedSpace Z] [DiscreteTopology A] [Group.FG A]
    (hV : ∀ j, IsOpen (V j)) (φ : Cocycle V →* PontryaginDual A)
    (hφ : φ.ker = gaugeSubgroup V)
    (hc : @Continuous _ _ (cocycleTopology V) inferInstance φ) :
    letI := classTopology V
    ∃ (n : ℕ) (f : Class V →* (Fin n → Circle)), IsClosedEmbedding f := by
  letI := classTopology V
  obtain ⟨n, g, hg, he⟩ := Characters.finite_character_embedding (A := A)
  exact ⟨n, (Characters.evaluate g).comp (classCharacterMap V φ hφ.ge),
    he.comp (classCharacterMap_isClosedEmbedding V hV φ hφ hc)⟩

end
end Ueda.Flat
