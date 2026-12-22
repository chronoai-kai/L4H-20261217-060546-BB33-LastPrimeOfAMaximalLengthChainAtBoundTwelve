-- SPDX-License-Identifier: CC-BY-4.0
import WindowCertificate

/-- Window maxima are unchanged at a queried gap if every compatible
discarded entry has a compatible retained entry with at least its score. -/
theorem GapScores.window_maxScore_eq_of_dominance
    {original retained : GapScores} (originalSorted : original.descending)
    (retainedSorted : retained.descending) {b d : ℕ}
    (subrow : ∀ entry ∈ retained, entry ∈ original)
    (covered : ∀ entry ∈ original, entry.1 ≤ d + b → d ≤ entry.1 + b →
      ∃ better ∈ retained, better.1 ≤ d + b ∧ d ≤ better.1 + b ∧ entry.2 ≤ better.2) :
    (original.window b d).maxScore = (retained.window b d).maxScore := by
  apply le_antisymm
  · apply (GapScores.window_maxScore_le_iff originalSorted).mpr
    intro entry member high low
    obtain ⟨better, kept, betterHigh, betterLow, scoreLe⟩ := covered entry member high low
    exact scoreLe.trans (GapScores.score_le_maxScore
      ((GapScores.mem_window retainedSorted).mpr ⟨kept, betterHigh, betterLow⟩))
  · apply (GapScores.window_maxScore_le_iff retainedSorted).mpr
    intro entry member high low
    exact GapScores.score_le_maxScore
      ((GapScores.mem_window originalSorted).mpr ⟨subrow entry member, high, low⟩)

/-- An upper certificate may store scores only for possible next steps.
The score before the final step, plus one, bounds the whole chain. -/
theorem primeChain_length_le_of_successor_scores (b upper : ℕ)
    (score : ℕ → ℕ → ℕ) (baseBound : 2 ≤ upper)
    (initial : ∀ r, primeChainTransition b 2 3 r → 2 ≤ score 3 (r - 3))
    (step : ∀ q r s, q < r → Nat.Prime r → primeChainTransition b q r s →
      0 < score q (r - q) → score q (r - q) + 1 ≤ score r (s - r))
    (bounded : ∀ q r, q < r → Nat.Prime r → 0 < score q (r - q) →
      score q (r - q) + 1 ≤ upper)
    {xs : List ℕ} (valid : chain181437 b xs) : xs.length ≤ upper := by
  by_cases short : xs.length ≤ 2
  · exact short.trans baseBound
  have beforeNext : ∀ i, i+2 < xs.length →
      i+2 ≤ score (xs.getD (i+1) 0) (xs.getD (i+2) 0 - xs.getD (i+1) 0) := by
    intro i
    induction i with
    | zero =>
      intro inRange
      obtain ⟨tail, rfl⟩ := valid.1
      exact initial _ (primeChain_transition valid (i := 0) inRange)
    | succ i ih =>
      intro inRange
      have earlier : i+2 < xs.length := by omega
      have left := primeChain_transition valid (i := i) earlier
      have right := primeChain_transition valid (i := i+1) (by omega)
      have prior := ih earlier
      have next := step _ _ _ left.1 left.2.1 right (by omega)
      calc
        i.succ + 2 = i + 2 + 1 := by omega
        _ ≤ score (xs.getD (i+1) 0) (xs.getD (i+2) 0 - xs.getD (i+1) 0) + 1 :=
          Nat.add_le_add_right prior 1
        _ ≤ _ := by simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using next
  let i := xs.length - 3
  have inRange : i+2 < xs.length := by dsimp [i]; omega
  have last := primeChain_transition valid (i := i) inRange
  have prior := beforeNext i inRange
  have cap := bounded _ _ last.1 last.2.1 (by omega)
  calc
    xs.length = i + 2 + 1 := by dsimp [i]; omega
    _ ≤ score (xs.getD (i+1) 0) (xs.getD (i+2) 0 - xs.getD (i+1) 0) + 1 :=
      Nat.add_le_add_right prior 1
    _ ≤ upper := cap

#print axioms GapScores.window_maxScore_eq_of_dominance
#print axioms primeChain_length_le_of_successor_scores
