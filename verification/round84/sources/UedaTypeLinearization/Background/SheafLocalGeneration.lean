module
public import UedaTypeLinearization.Background.CoherentAnalyticModules
public import Mathlib.Topology.Sheaves.Module
public import UedaTypeLinearization.Background.AnalyticFunctionRealization

/-! A categorical family of generating sections generates locally in
the ordinary sectionwise sense. This is proved by the subsheaf of local
linear combinations and the epi property, without assuming exactness
of a global-sections functor. -/
@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite Limits
namespace Ueda.SheafGeneration
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat (TopCat.of Y)}
variable (M : SheafOfModules.{0} R)

abbrev res {U V : Opens Y} (h : V ≤ U) (s : M.val.obj (op U)) : M.val.obj (op V) :=
  M.val.map (homOfLE h).op s

@[simp] theorem res_id (U : Opens Y) (s : M.val.obj (op U)) : res M le_rfl s = s := by
  change M.val.map (𝟙 (op U)) s = s
  simp

@[simp] theorem res_comp {U V W : Opens Y} (hVU : V ≤ U) (hWV : W ≤ V)
    (s : M.val.obj (op U)) : res M hWV (res M hVU s) = res M (hWV.trans hVU) s := by
  exact (M.val.map_comp_apply (homOfLE hVU).op (homOfLE hWV).op s).symm

theorem res_add {U V : Opens Y} (h : V ≤ U) (s t : M.val.obj (op U)) :
    res M h (s + t) = res M h s + res M h t := (M.val.map _).hom.map_add _ _

theorem res_smul {U V : Opens Y} (h : V ≤ U) (r : R.obj.obj (op U))
    (s : M.val.obj (op U)) :
    res M h (r • s) = R.obj.map (homOfLE h).op r • res M h s := M.val.map_smul _ _ _

def LocallyMem (P : M.val.Submodule) (U : Opens Y) (s : M.val.obj (op U)) : Prop :=
  ∀ p ∈ U, ∃ (V : Opens Y) (hVU : V ≤ U), p ∈ V ∧ res M hVU s ∈ P.obj (op V)

theorem locallyMem_of_mem (P : M.val.Submodule) {U : Opens Y} {s : M.val.obj (op U)}
    (hs : s ∈ P.obj (op U)) : LocallyMem M P U s := by
  intro p hp
  exact ⟨U, le_rfl, hp, by simpa only [res_id] using hs⟩

theorem locallyMem_res (P : M.val.Submodule) {U V : Opens Y} (hVU : V ≤ U)
    {s : M.val.obj (op U)} (hs : LocallyMem M P U s) : LocallyMem M P V (res M hVU s) := by
  intro p hp
  obtain ⟨W, hWU, hpW, hw⟩ := hs p (hVU hp)
  refine ⟨W ⊓ V, inf_le_right, ⟨hpW, hp⟩, ?_⟩
  have h := P.map_mem (homOfLE (show W ⊓ V ≤ W from inf_le_left)).op hw
  change res M inf_le_left (res M hWU s) ∈ P.obj (op (W ⊓ V)) at h
  simpa only [res_comp] using h

def localClosure (P : M.val.Submodule) : M.Submodule where
  obj U := {
    carrier := {s | LocallyMem M P U.unop s}
    zero_mem' := locallyMem_of_mem M P (P.obj U).zero_mem
    add_mem' := by
      intro s t hs ht p hp
      obtain ⟨V, hVU, hpV, hv⟩ := hs p hp
      obtain ⟨W, hWU, hpW, hw⟩ := ht p hp
      let T := V ⊓ W
      have hTU : T ≤ U.unop := inf_le_left.trans hVU
      have hsT : res M hTU s ∈ P.obj (op T) := by
        have hh := P.map_mem (homOfLE (show T ≤ V from inf_le_left)).op hv
        change res M inf_le_left (res M hVU s) ∈ P.obj (op T) at hh
        simpa only [res_comp] using hh
      have htT : res M hTU t ∈ P.obj (op T) := by
        have hh := P.map_mem (homOfLE (show T ≤ W from inf_le_right)).op hw
        change res M inf_le_right (res M hWU t) ∈ P.obj (op T) at hh
        simpa only [res_comp] using hh
      exact ⟨T, hTU, ⟨hpV, hpW⟩, by rw [res_add]; exact (P.obj (op T)).add_mem hsT htT⟩
    smul_mem' := by
      intro r s hs p hp
      obtain ⟨V, hVU, hpV, hv⟩ := hs p hp
      refine ⟨V, hVU, hpV, ?_⟩
      rw [res_smul]
      exact (P.obj (op V)).smul_mem _ hv }
  map f := fun _ hs => locallyMem_res M P f.unop.le hs
  isSheaf := by
    intro U s hcover p hp
    obtain ⟨V, i, hs, hpV⟩ := hcover p hp
    obtain ⟨W, hWV, hpW, hw⟩ := hs p hpV
    refine ⟨W, hWV.trans i.le, hpW, ?_⟩
    change res M hWV (res M i.le s) ∈ P.obj (op W) at hw
    simpa only [res_comp] using hw

def spanPresheaf {I : Type} (s : I → M.sections) : M.val.Submodule where
  obj U := Submodule.span (R.obj.obj U) (Set.range (fun i => (s i).val U))
  map f := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    change M.val.map f ((s i).val _) ∈ Submodule.span _ _
    rw [PresheafOfModules.sections_property]
    exact Submodule.subset_span (mem_range_self i)

theorem generatingSections_locally_span (G : M.GeneratingSections)
    (U : Opens Y) (t : M.val.obj (op U)) :
    LocallyMem M (spanPresheaf M G.s) U t := by
  classical
  let P := spanPresheaf M G.s
  let N := localClosure M P
  let sN : G.I → N.toSheafOfModules.sections := fun i =>
    PresheafOfModules.sectionsMk
      (fun U => ⟨(G.s i).val U, locallyMem_of_mem M P (Submodule.subset_span (mem_range_self i))⟩)
      (fun {_ _} f => Subtype.ext ((G.s i).property f))
  let lift : SheafOfModules.free G.I ⟶ N.toSheafOfModules :=
    N.toSheafOfModules.freeHomEquiv.symm sN
  have hfac : lift ≫ N.ι = G.π := by
    rw [show lift = N.toSheafOfModules.freeHomEquiv.symm sN from rfl,
      SheafOfModules.freeHomEquiv_symm_comp]
    apply congrArg M.freeHomEquiv.symm
    funext i
    apply PresheafOfModules.sections_ext
    intro V
    rfl
  haveI : Epi (lift ≫ N.ι) := by rw [hfac]; infer_instance
  haveI : Epi N.ι := epi_of_epi lift N.ι
  haveI : IsIso N.ι := isIso_of_mono_of_epi N.ι
  let v := (inv N.ι).val.app (op U) t
  have hv : v.val = t := by
    have h := congrArg (fun f : M ⟶ M => f.val.app (op U) t) (IsIso.inv_hom_id N.ι)
    exact h
  have hmem : LocallyMem M P U v.val := v.property
  simpa only [hv] using hmem

/-- The actual restriction to an open subspace. Evaluation on `V` is
definitionally evaluation of the original sheaf on its image in `Y`. -/
abbrev onOpen (U : Opens Y) :=
  (U.sheafOfModulesEquivOver R).functor.obj (M.over U)

theorem exists_generators_on_open [M.IsFiniteType] (p : Y) :
    ∃ (U : Opens Y), p ∈ U ∧
      ∃ G : (onOpen M U).GeneratingSections, G.IsFiniteType := by
  obtain ⟨σ, hσ⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  letI := hσ
  obtain ⟨V, i, hv, hp⟩ := σ.coversTop (⊤ : Opens Y) p (Set.mem_univ p)
  obtain ⟨j, ⟨f⟩⟩ := (Sieve.mem_ofObjects_iff ..).mp hv
  let G := (σ.generators j).map ((σ.X j).sheafOfModulesEquivOver R).functor
    ((σ.X j).sheafOfModulesEquivOverUnit R).symm
  haveI : (σ.generators j).IsFiniteType := hσ.isFiniteType j
  exact ⟨σ.X j, f.le hp, G, inferInstance⟩

end
end Ueda.SheafGeneration
