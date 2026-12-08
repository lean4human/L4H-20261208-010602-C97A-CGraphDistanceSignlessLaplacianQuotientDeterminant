-- trureturing-ref: 5946c2135a8058501e3e5253290a7f766ae1443c
import Target
import D5.S3.Combinatorics.SpectralGraph.MandalMannaDQQuotientDeterminant

open Polynomial
open D5.S1.Words.AdmissibleWords.AdmissibleCount
open D5.S3.Combinatorics.SpectralGraph.MandalMannaDQQuotientDeterminant

private theorem noAdjacent_iff_adm (m : ℕ) (w : Fin m → Bool) :
    CGraphDQ.noAdjacent m w ↔ Adm m w := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more m _ ih => rw [CGraphDQ.noAdjacent, Adm, ih]

private theorem matchingSum_eq_upstream (m : ℕ) (d s : ℕ → ℚ[X]) :
    CGraphDQ.matchingSum m d s = matchingSum m d s := by
  classical
  unfold CGraphDQ.matchingSum matchingSum
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  have hMatching : CGraphDQ.isMatching w ↔ pathMatching w := by
    change (CGraphDQ.noAdjacent m w ∧ (∀ i : Fin m, i.val + 1 = m → w i = false)) ↔
      (Adm m w ∧ (∀ i : Fin m, i.val + 1 = m → w i = false))
    rw [noAdjacent_iff_adm]
  have hWeight : CGraphDQ.matchingWeight d s w = matchingWeight d s w := rfl
  simp only [hMatching, hWeight]

private theorem continuant_eq_upstream (m : ℕ) (d s : ℕ → ℚ[X]) :
    CGraphDQ.continuant d s m = continuant d s m := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more m ih ih1 => rw [CGraphDQ.continuant, continuant, ih, ih1]

theorem wishpool_solution : wishpool_target_prop := by
  intro m hm heven α hα
  dsimp only
  rw [matchingSum_eq_upstream, continuant_eq_upstream]
  exact result m hm heven α hα
