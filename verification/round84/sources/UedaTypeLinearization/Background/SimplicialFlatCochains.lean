module
public import UedaTypeLinearization.Background.FiniteTriangulationStars
public import UedaTypeLinearization.Background.SimplicialPeriods
public import UedaTypeLinearization.Background.FlatCoverClassEmbedding

/-! Actual open-star cocycles are evaluated on edges and then on cycles.
The zero-period criterion is the ordinary locally constant gauge criterion.
All evaluation points and comparisons on overlaps are constructed. -/
@[expose] public section
open Set Topology
namespace Ueda.Simplicial
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

def facePoint (s : Finset (Fin n)) (hs : s ∈ K.faces) : Realization K :=
  ⟨center s, center_mem K hs⟩

theorem facePoint_mem_star (s : Finset (Fin n)) (hs : s ∈ K.faces)
    {i : Fin n} (hi : i ∈ s) : facePoint K s hs ∈ star K i :=
  center_pos (K.isRelLowerSet_faces hs).1 hi

def edgePoint (e : Edge K) : ↥(star K e.val.1 ∩ star K e.val.2) :=
  ⟨facePoint K {e.val.1,e.val.2} e.property,
    facePoint_mem_star K _ _ (by simp), facePoint_mem_star K _ _ (by simp)⟩

theorem star_pair_contractible (e : Edge K) :
    ContractibleSpace ↥(star K e.val.1 ∩ star K e.val.2) := by
  have he : star K e.val.1 ∩ star K e.val.2 =
      starIntersection K {e.val.1,e.val.2} := by
    ext x
    simp [star, starIntersection]
  rw [he]
  exact starIntersection_contractible K e.property

def edgeValue (t : Flat.Cocycle (star K)) (e : Edge K) : Circle :=
  t.val e.val.1 e.val.2 (edgePoint K e)

theorem edgeValue_eq (t : Flat.Cocycle (star K)) (e : Edge K)
    (x : ↥(star K e.val.1 ∩ star K e.val.2)) :
    edgeValue K t e = t.val e.val.1 e.val.2 x := by
  letI := star_pair_contractible K e
  exact (t.val e.val.1 e.val.2).isLocallyConstant.apply_eq_of_isPreconnected
    isPreconnected_univ (mem_univ _) (mem_univ _)

theorem edgeValue_triangle (t : Flat.Cocycle (star K)) (s : Triangle K) :
    edgeValue K t (edge01 K s) * edgeValue K t (edge12 K s) =
      edgeValue K t (edge02 K s) := by
  let x := facePoint K {s.val.1,s.val.2.1,s.val.2.2} s.property
  have h0 : x ∈ star K s.val.1 := facePoint_mem_star K _ _ (by simp)
  have h1 : x ∈ star K s.val.2.1 := facePoint_mem_star K _ _ (by simp)
  have h2 : x ∈ star K s.val.2.2 := facePoint_mem_star K _ _ (by simp)
  rw [edgeValue_eq K t (edge01 K s) ⟨x,h0,h1⟩,
    edgeValue_eq K t (edge12 K s) ⟨x,h1,h2⟩,
    edgeValue_eq K t (edge02 K s) ⟨x,h0,h2⟩]
  exact t.law (star K) _ _ _ x h0 h1 h2

def edgeForm (t : Flat.Cocycle (star K)) : OneChains K →ₗ[ℤ] Additive Circle :=
  Finsupp.linearCombination ℤ (fun e => Additive.ofMul (edgeValue K t e))

@[simp] theorem edgeForm_single (t : Flat.Cocycle (star K)) (e : Edge K) :
    edgeForm K t (Finsupp.single e 1) = Additive.ofMul (edgeValue K t e) := by
  simp [edgeForm]

theorem edgeForm_closed (t : Flat.Cocycle (star K)) :
    (edgeForm K t).comp (boundaryTwo K) = 0 := by
  apply Finsupp.lhom_ext'
  intro s
  ext : 1
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, boundaryTwo, Finsupp.linearCombination_single,
    one_smul, map_add, map_sub, edgeForm_single, LinearMap.zero_apply]
  have h : Additive.ofMul (edgeValue K t (edge01 K s)) +
      Additive.ofMul (edgeValue K t (edge12 K s)) =
      Additive.ofMul (edgeValue K t (edge02 K s)) := edgeValue_triangle K t s
  rw [show Additive.ofMul (edgeValue K t (edge12 K s)) -
      Additive.ofMul (edgeValue K t (edge02 K s)) +
      Additive.ofMul (edgeValue K t (edge01 K s)) =
      (Additive.ofMul (edgeValue K t (edge01 K s)) +
      Additive.ofMul (edgeValue K t (edge12 K s))) -
      Additive.ofMul (edgeValue K t (edge02 K s)) by abel, h, sub_self]

def flatPeriods (t : Flat.Cocycle (star K)) : H1 K →ₗ[ℤ] Additive Circle :=
  periods K (edgeForm K t) (edgeForm_closed K t)

theorem flatPeriods_zero_implies_gauge (t : Flat.Cocycle (star K))
    (ht : flatPeriods K t = 0) : ∃ u : Flat.Cochain (star K),
      Flat.coboundary _ u = t := by
  obtain ⟨g, hg⟩ := (periods_zero_iff K (edgeForm K t) (edgeForm_closed K t)).mp ht
  let u : Flat.Cochain (star K) := fun i =>
    LocallyConstant.const _ (Additive.toMul (-g (Finsupp.single i 1)))
  refine ⟨u, ?_⟩
  apply Subtype.ext
  funext i j
  apply LocallyConstant.ext
  intro x
  have he : {i,j} ∈ K.faces := starIntersection_face K (by simp) ⟨x.val, by
    simpa [starIntersection, star] using x.property⟩
  let e : Edge K := ⟨(i,j),he⟩
  have hh := DFunLike.congr_fun hg (Finsupp.single e 1)
  simp only [LinearMap.comp_apply, boundaryOne, Finsupp.linearCombination_single,
    one_smul, map_sub, edgeForm_single] at hh
  have hh' : -g (Finsupp.single i 1) - (-g (Finsupp.single j 1)) =
      Additive.ofMul (edgeValue K t e) := by
    change g (Finsupp.single j 1) - g (Finsupp.single i 1) = _ at hh
    simpa only [sub_neg_eq_add, neg_add_eq_sub] using hh
  change Additive.toMul (-g (Finsupp.single i 1)) /
    Additive.toMul (-g (Finsupp.single j 1)) = t.val i j x
  have hh'' := congrArg Additive.toMul hh'
  exact hh''.trans (edgeValue_eq K t e x)

def vertexGauge (u : Flat.Cochain (star K)) (i : Fin n) : Circle := by
  classical
  exact if h : {i} ∈ K.faces then
    u i ⟨facePoint K {i} h, facePoint_mem_star K _ _ (by simp)⟩ else 1

theorem vertexGauge_eq (u : Flat.Cochain (star K)) (i : Fin n) (x : star K i) :
    vertexGauge K u i = u i x := by
  have hi : {i} ∈ K.faces := starIntersection_face K (by simp) ⟨x.val, by
    simpa [starIntersection, star] using x.property⟩
  have he : star K i = starIntersection K {i} := by ext y; simp [star,starIntersection]
  letI : ContractibleSpace (star K i) := by rw [he]; exact starIntersection_contractible K hi
  classical
  rw [vertexGauge, dif_pos hi]
  exact (u i).isLocallyConstant.apply_eq_of_isPreconnected
    isPreconnected_univ (mem_univ _) (mem_univ _)

theorem gauge_implies_flatPeriods_zero (u : Flat.Cochain (star K)) :
    flatPeriods K (Flat.coboundary _ u) = 0 := by
  let g : ZeroChains (n := n) →ₗ[ℤ] Additive Circle :=
    Finsupp.linearCombination ℤ (fun i => -Additive.ofMul (vertexGauge K u i))
  apply (periods_zero_iff K _ _).mpr
  refine ⟨g, ?_⟩
  apply Finsupp.lhom_ext'
  intro e
  ext : 1
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, boundaryOne, Finsupp.linearCombination_single,
    one_smul, map_sub, edgeForm_single, g]
  change -Additive.ofMul (vertexGauge K u e.val.2) -
    (-Additive.ofMul (vertexGauge K u e.val.1)) =
    Additive.ofMul (u e.val.1 ⟨(edgePoint K e).val, (edgePoint K e).property.1⟩ /
      u e.val.2 ⟨(edgePoint K e).val, (edgePoint K e).property.2⟩)
  rw [vertexGauge_eq K u e.val.1
    ⟨(edgePoint K e).val, (edgePoint K e).property.1⟩,
    vertexGauge_eq K u e.val.2
    ⟨(edgePoint K e).val, (edgePoint K e).property.2⟩]
  exact neg_sub_neg _ _

theorem flatPeriods_zero_iff_gauge (t : Flat.Cocycle (star K)) :
    flatPeriods K t = 0 ↔ ∃ u : Flat.Cochain (star K), Flat.coboundary _ u = t := by
  constructor
  · exact flatPeriods_zero_implies_gauge K t
  · rintro ⟨u,rfl⟩
    exact gauge_implies_flatPeriods_zero K u

end
end Ueda.Simplicial
