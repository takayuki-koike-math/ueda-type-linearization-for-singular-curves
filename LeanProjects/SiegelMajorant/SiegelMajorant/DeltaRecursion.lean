module

public import SiegelMajorant.DeltaPartitions

/-!
# The recursively defined small-divisor sequence

Koike's lecture notes, version 1.2, p. 211. We construct the sequence by
well-founded recursion on the index and verify the maximum characterization.
The value at zero is set to 1 and is irrelevant to positive-index partitions.
The construction is noncomputable; it is not a partition enumeration algorithm.
-/

namespace SiegelMajorant

/-- Maximum weight of an admissible partition; the value below 2 is a dummy. -/
public noncomputable def deltaOmega (δ : ℕ → ℝ) (k : ℕ) : ℝ :=
  if hk : 2 ≤ k then
    vertexProduct δ (Classical.choose (delta_partition_max δ k hk))
  else 1

/-- The maximum is achieved by an admissible partition. -/
public theorem deltaOmega_spec (δ : ℕ → ℝ) (k : ℕ) (hk : 2 ≤ k) :
    ∃ xs : List ℕ, deltaAdmissible k xs ∧
      deltaOmega δ k = vertexProduct δ xs ∧
      ∀ ys : List ℕ, deltaAdmissible k ys →
        vertexProduct δ ys ≤ vertexProduct δ xs := by
  let xs := Classical.choose (delta_partition_max δ k hk)
  have h := Classical.choose_spec (delta_partition_max δ k hk)
  refine ⟨xs, h.1, ?_, h.2⟩
  simp only [deltaOmega, dif_pos hk, xs]

private theorem delta_vertex_congr (f g : ℕ → ℝ) (xs : List ℕ)
    (h : ∀ j ∈ xs, f j = g j) : vertexProduct f xs = vertexProduct g xs := by
  induction xs with
  | nil => simp [vertexProduct]
  | cons a xs ih =>
    simp only [vertexProduct]
    rw [h a (by simp), ih (fun j hj => h j (List.mem_cons_of_mem a hj))]

/-- Only the values at indices below k can affect the maximum at k. -/
public theorem deltaOmega_congr (f g : ℕ → ℝ) (k : ℕ) (hk : 2 ≤ k)
    (h : ∀ j < k, f j = g j) : deltaOmega f k = deltaOmega g k := by
  obtain ⟨xs, hxs, hfx, hfm⟩ := deltaOmega_spec f k hk
  obtain ⟨ys, hys, hgy, hgm⟩ := deltaOmega_spec g k hk
  have hx : vertexProduct f xs = vertexProduct g xs :=
    delta_vertex_congr f g xs (fun j hj => h j (delta_admissible_entry_lt k xs hxs j hj))
  have hy : vertexProduct f ys = vertexProduct g ys :=
    delta_vertex_congr f g ys (fun j hj => h j (delta_admissible_entry_lt k ys hys j hj))
  apply le_antisymm
  · calc
      deltaOmega f k = vertexProduct f xs := hfx
      _ = vertexProduct g xs := hx
      _ ≤ vertexProduct g ys := hgm xs hxs
      _ = deltaOmega g k := hgy.symm
  · calc
      deltaOmega g k = vertexProduct g ys := hgy
      _ = vertexProduct f ys := hy.symm
      _ ≤ vertexProduct f xs := hfm ys hys
      _ = deltaOmega f k := hfx.symm

/-- One recursion step uses only indices strictly below k. -/
private noncomputable def deltaStep (e : ℕ → ℝ) (k : ℕ)
    (prev : ∀ j : ℕ, j < k → ℝ) : ℝ :=
  if 2 ≤ k then
    deltaOmega (fun j : ℕ => if h : j < k then prev j h else 0) k / e (k - 1)
  else 1

/-- The actual sequence, constructed without postulating a solution. -/
public noncomputable def deltaSequence (e : ℕ → ℝ) : ℕ → ℝ :=
  Nat.lt_wfRel.wf.fix (C := fun _ => ℝ) (deltaStep e)

private theorem deltaSequence_step (e : ℕ → ℝ) (k : ℕ) :
    deltaSequence e k = deltaStep e k (fun j _ => deltaSequence e j) := by
  exact WellFounded.fix_eq Nat.lt_wfRel.wf (deltaStep e) k

/-- The initial value in the notes. -/
public theorem deltaSequence_one (e : ℕ → ℝ) : deltaSequence e 1 = 1 := by
  rw [deltaSequence_step]
  simp [deltaStep]

/-- The recursion equation, with the maximum taken over the actual sequence. -/
public theorem deltaSequence_eq (e : ℕ → ℝ) (k : ℕ) (hk : 2 ≤ k) :
    deltaSequence e k = deltaOmega (deltaSequence e) k / e (k - 1) := by
  rw [deltaSequence_step]
  unfold deltaStep
  rw [if_pos hk]
  have hc : deltaOmega (fun j : ℕ => if h : j < k then deltaSequence e j else 0) k =
      deltaOmega (deltaSequence e) k := by
    apply deltaOmega_congr _ _ k hk
    intro j hj
    simp [hj]
  exact congrArg (fun x : ℝ => x / e (k - 1)) hc

private theorem delta_vertex_pos (f : ℕ → ℝ) (xs : List ℕ)
    (h : ∀ j ∈ xs, 0 < f j) : 0 < vertexProduct f xs := by
  induction xs with
  | nil => simp [vertexProduct]
  | cons a xs ih =>
    simp only [vertexProduct]
    exact mul_pos (h a (by simp)) (ih (fun j hj => h j (List.mem_cons_of_mem a hj)))

/-- Positivity follows from strong induction and the attained maximum. -/
public theorem deltaSequence_pos (e : ℕ → ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j) (k : ℕ) : 0 < deltaSequence e k := by
  refine Nat.lt_wfRel.wf.induction (C := fun n : ℕ => 0 < deltaSequence e n) k (fun n ih => ?_)
  by_cases hn : 2 ≤ n
  · rw [deltaSequence_eq e n hn]
    obtain ⟨xs, hxs, hx, _⟩ := deltaOmega_spec (deltaSequence e) n hn
    rw [hx]
    exact div_pos
      (delta_vertex_pos (deltaSequence e) xs
        (fun j hj => ih j (delta_admissible_entry_lt n xs hxs j hj)))
      (he (n - 1) (by omega))
  · rw [deltaSequence_step]
    simp [deltaStep, hn]

/-- A maximizing partition for the actual recursion, useful in Lemma II.1.7. -/
public theorem deltaSequence_max (e : ℕ → ℝ) (k : ℕ) (hk : 2 ≤ k) :
    ∃ xs : List ℕ, deltaAdmissible k xs ∧
      deltaSequence e k = vertexProduct (deltaSequence e) xs / e (k - 1) ∧
      ∀ ys : List ℕ, deltaAdmissible k ys →
        vertexProduct (deltaSequence e) ys ≤ vertexProduct (deltaSequence e) xs := by
  obtain ⟨xs, hxs, hx, hm⟩ := deltaOmega_spec (deltaSequence e) k hk
  refine ⟨xs, hxs, ?_, hm⟩
  rw [deltaSequence_eq e k hk, hx]

/-- Every admissible product divided by the positive small divisor is bounded
by the actual sequence value. -/
public theorem deltaSequence_candidate_le (e : ℕ → ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j) (k : ℕ) (hk : 2 ≤ k)
    (ys : List ℕ) (hy : deltaAdmissible k ys) :
    vertexProduct (deltaSequence e) ys / e (k - 1) ≤ deltaSequence e k := by
  obtain ⟨xs, _, hx, hm⟩ := deltaSequence_max e k hk
  rw [hx]
  exact div_le_div_of_nonneg_right (hm ys hy) (he (k - 1) (by omega)).le

end SiegelMajorant

#print axioms SiegelMajorant.deltaOmega_spec
#print axioms SiegelMajorant.deltaOmega_congr
#print axioms SiegelMajorant.deltaSequence_one
#print axioms SiegelMajorant.deltaSequence_eq
#print axioms SiegelMajorant.deltaSequence_pos
#print axioms SiegelMajorant.deltaSequence_max
#print axioms SiegelMajorant.deltaSequence_candidate_le
