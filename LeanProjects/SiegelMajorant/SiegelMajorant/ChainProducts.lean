module

public import SiegelMajorant.SmallDivisorBounds
public import SiegelMajorant.GapMergeBounds

/-!
# Products along a finite chain

Algebraic bookkeeping for the deletion induction in Lemma II.1.6
of Koike's lecture notes, version 1.2, pp. 212–213.
The edge from 0 to the first index accounts for the initial factor m₀^α.
No decreasing-order hypothesis is needed for the product identities below.
-/

namespace SiegelMajorant

/-- Product of weights attached to the entries of a finite list. -/
@[expose] public noncomputable def vertexProduct (f : ℕ → ℝ) : List ℕ → ℝ
  | [] => 1
  | a :: xs => f a * vertexProduct f xs

/-- Product of edge weights along a list, starting at the anchor `p`. -/
@[expose] public noncomputable def edgeProduct (w : ℕ → ℕ → ℝ)
    (p : ℕ) (xs : List ℕ) : ℝ :=
  match xs with
  | [] => 1
  | a :: rest => w p a * edgeProduct w a rest

/-- The gap weight uses the absolute value of the difference of the indices. -/
@[expose] public noncomputable def gapWeight (α : ℝ) (p q : ℕ) : ℝ :=
  |(p : ℝ) - (q : ℝ)| ^ α

/-- Starting at 0 gives the first-index factor and all consecutive gaps. -/
@[expose] public noncomputable def chainGapProduct (α : ℝ) (xs : List ℕ) : ℝ :=
  edgeProduct (gapWeight α) 0 xs

/-- Product of reciprocals at the indices of a finite list. -/
@[expose] public noncomputable def chainReciprocalProduct
    (e : ℕ → ℝ) (xs : List ℕ) : ℝ :=
  vertexProduct (fun n => 1 / e n) xs

/-- Splitting a path at the vertex `a` factors its edge product. -/
public theorem edgeProduct_split (w : ℕ → ℕ → ℝ) (p a : ℕ)
    (pre post : List ℕ) :
    edgeProduct w p (pre ++ a :: post) =
      edgeProduct w p (pre ++ [a]) * edgeProduct w a post := by
  induction pre generalizing p with
  | nil => simp [edgeProduct]
  | cons b pre ih =>
    change w p b * edgeProduct w b (pre ++ a :: post) =
      (w p b * edgeProduct w b (pre ++ [a])) * edgeProduct w a post
    rw [ih b, mul_assoc]

/-- Deleting one entry separates its vertex weight from the other factors. -/
public theorem vertexProduct_delete (f : ℕ → ℝ) (b : ℕ)
    (pre post : List ℕ) :
    vertexProduct f (pre ++ b :: post) =
      f b * vertexProduct f (pre ++ post) := by
  induction pre with
  | nil => rfl
  | cons a pre ih =>
    change f a * vertexProduct f (pre ++ b :: post) =
      f b * (f a * vertexProduct f (pre ++ post))
    rw [ih]
    ac_rfl

/-- The original edge product around an interior vertex `b`. -/
public theorem edgeProduct_before_delete (w : ℕ → ℕ → ℝ)
    (p a b c : ℕ) (pre post : List ℕ) :
    edgeProduct w p (pre ++ a :: b :: c :: post) =
      (edgeProduct w p (pre ++ [a]) * edgeProduct w c post) *
        w a b * w b c := by
  rw [edgeProduct_split w p a pre (b :: c :: post)]
  simp only [edgeProduct]
  ac_rfl

/-- After deleting `b`, its two neighboring edges become a single edge. -/
public theorem edgeProduct_after_delete (w : ℕ → ℕ → ℝ)
    (p a c : ℕ) (pre post : List ℕ) :
    edgeProduct w p (pre ++ a :: c :: post) =
      (edgeProduct w p (pre ++ [a]) * edgeProduct w c post) * w a c := by
  rw [edgeProduct_split w p a pre (c :: post)]
  simp only [edgeProduct]
  ac_rfl

/-- Products of nonnegative edge weights are nonnegative. -/
public theorem edgeProduct_nonneg (w : ℕ → ℕ → ℝ)
    (hw : ∀ p q : ℕ, 0 ≤ w p q) (p : ℕ) (xs : List ℕ) :
    0 ≤ edgeProduct w p xs := by
  induction xs generalizing p with
  | nil => simpa [edgeProduct] using (zero_le_one : (0 : ℝ) ≤ 1)
  | cons a xs ih =>
    change 0 ≤ w p a * edgeProduct w a xs
    exact mul_nonneg (hw p a) (ih a)

/-- In particular, the gap products are nonnegative. -/
public theorem chainGapProduct_nonneg (α : ℝ) (xs : List ℕ) :
    0 ≤ chainGapProduct α xs := by
  unfold chainGapProduct
  apply edgeProduct_nonneg
  intro p q
  exact Real.rpow_nonneg (abs_nonneg _) α

end SiegelMajorant

#print axioms SiegelMajorant.edgeProduct_split
#print axioms SiegelMajorant.vertexProduct_delete
#print axioms SiegelMajorant.edgeProduct_before_delete
#print axioms SiegelMajorant.edgeProduct_after_delete
#print axioms SiegelMajorant.edgeProduct_nonneg
#print axioms SiegelMajorant.chainGapProduct_nonneg
