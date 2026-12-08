import Mathlib

/-!
The quotient entries come from Manna–Mandal–Tura, arXiv:2611.06981v1,
Theorem 10.5, and Mandal–Manna, arXiv:2610.08599v1, Theorem 4.3.
The matching and continuant formulas are adapted from trureturing (Apache-2.0),
revision 5946c2135a8058501e3e5253290a7f766ae1443c.
-/

open Polynomial

/-- Extend the block sizes to natural indices. All quotient entries use indices below m. -/
def CGraphDQ.blockSize {m : ℕ} (a : Fin m → ℕ) (i : ℕ) : ℕ :=
  if h : i < m then a ⟨i, h⟩ else 0

/-- The within-block distance, with Lean's zero-based block indices. -/
def CGraphDQ.withinDistance (i : ℕ) : ℚ :=
  if i % 2 = 0 then 1 else 2

/-- The distance from block i to an earlier block. -/
def CGraphDQ.crossDistance (i : ℕ) : ℚ :=
  3 - CGraphDQ.withinDistance i

/-- The actual transmission of a vertex in block i is its distance row sum. -/
def CGraphDQ.transmission (m : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℚ :=
  ((a i : ℚ) - 1) * CGraphDQ.withinDistance i +
    ∑ j ∈ Finset.range m, if i = j then 0 else (a j : ℚ) * CGraphDQ.crossDistance (max i j)

/-- The equitable quotient of D^Q, with entries lifted to ℚ[X] for xI - Q. -/
noncomputable def CGraphDQ.quotient (m : ℕ) (a : ℕ → ℕ) (T : ℕ → ℚ) :
    Matrix (Fin m) (Fin m) ℚ[X] :=
  fun i j => C (if i = j then T i.val + ((a i.val : ℚ) - 1) * CGraphDQ.withinDistance i.val
    else (a j.val : ℚ) * CGraphDQ.crossDistance (max i.val j.val))

/-- The diagonal of the characteristic matrix after dividing each column by its block size. -/
noncomputable def CGraphDQ.normalizedDiagonal (a : ℕ → ℕ) (T : ℕ → ℚ) (i : ℕ) : ℚ[X] :=
  (X - C (T i) + C (CGraphDQ.withinDistance i)) * C ((a i : ℚ)⁻¹) -
    C (CGraphDQ.withinDistance i)

noncomputable def CGraphDQ.diagonalWeight (m : ℕ) (b : ℕ → ℚ[X]) (i : ℕ) : ℚ[X] :=
  if i + 1 < m then b i + b (i + 1) + 2 * C (CGraphDQ.crossDistance (i + 1)) else b i

noncomputable def CGraphDQ.edgeWeight (b : ℕ → ℚ[X]) (i : ℕ) : ℚ[X] :=
  -b (i + 1) - C (CGraphDQ.crossDistance (i + 1))

/-- Two adjacent bits cannot both select an edge. -/
def CGraphDQ.noAdjacent : (m : ℕ) → (Fin m → Bool) → Prop
  | 0, _ => True
  | 1, _ => True
  | m + 2, w => (¬ (w 0 ∧ w 1)) ∧ CGraphDQ.noAdjacent (m + 1) (Fin.tail w)

/-- Read the path from right to left. A true bit selects the edge to the next
vertex in that order. The final bit is false because the final vertex has no next vertex. -/
def CGraphDQ.isMatching {m : ℕ} (w : Fin m → Bool) : Prop :=
  CGraphDQ.noAdjacent m w ∧ ∀ i : Fin m, i.val + 1 = m → w i = false

/-- Each selected edge contributes -s² and each uncovered vertex contributes d. -/
noncomputable def CGraphDQ.matchingWeight {m : ℕ} (d s : ℕ → ℚ[X])
    (w : Fin m → Bool) : ℚ[X] :=
  (∏ i : Fin m, if w i then -(s (m - 2 - i.val)) ^ 2 else 1) *
    (∏ i : Fin m,
      if w i || (if h : 0 < i.val then w ⟨i.val - 1, by omega⟩ else false)
      then 1 else d (m - 1 - i.val))

open Classical in
noncomputable def CGraphDQ.matchingSum (m : ℕ) (d s : ℕ → ℚ[X]) : ℚ[X] :=
  ∑ w ∈ Finset.univ.filter (CGraphDQ.isMatching (m := m)), CGraphDQ.matchingWeight d s w

noncomputable def CGraphDQ.continuant (d s : ℕ → ℚ[X]) : ℕ → ℚ[X]
  | 0 => 1
  | 1 => d 0
  | m + 2 => d (m + 1) * CGraphDQ.continuant d s (m + 1) - s m ^ 2 * CGraphDQ.continuant d s m

/-- Open Problem 14.6, determinant clause. Both formulas hold as identities in ℚ[X]. -/
def wishpool_target_prop : Prop :=
  ∀ (m : ℕ), 2 ≤ m → Even m → ∀ (α : Fin m → ℕ), (∀ i, 0 < α i) →
    let a := CGraphDQ.blockSize α
    let T := CGraphDQ.transmission m a
    let b := CGraphDQ.normalizedDiagonal a T
    let d := CGraphDQ.diagonalWeight m b
    let s := CGraphDQ.edgeWeight b
    ((X : ℚ[X]) • (1 : Matrix (Fin m) (Fin m) ℚ[X]) - CGraphDQ.quotient m a T).det =
      (∏ i : Fin m, C (α i : ℚ)) * CGraphDQ.matchingSum m d s ∧
    CGraphDQ.matchingSum m d s = CGraphDQ.continuant d s m
