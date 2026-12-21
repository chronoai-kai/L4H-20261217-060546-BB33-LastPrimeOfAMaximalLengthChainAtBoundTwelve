import FrontierCertificate

abbrev GapScores := List (ℕ × ℕ)

def GapScores.descending (row : GapScores) : Prop :=
  row.Pairwise fun left right => right.1 ≤ left.1

def GapScores.maxScore (row : GapScores) : ℕ :=
  row.foldr (fun entry score => max entry.2 score) 0

theorem GapScores.score_le_maxScore {row : GapScores} {entry : ℕ × ℕ}
    (member : entry ∈ row) : entry.2 ≤ row.maxScore := by
  induction row with
  | nil => simp at member
  | cons first rest ih =>
      rcases List.mem_cons.mp member with rfl | inRest
      · exact le_max_left _ _
      · exact (ih inRest).trans (le_max_right _ _)

theorem GapScores.maxScore_le {row : GapScores} {limit : ℕ}
    (cap : ∀ entry ∈ row, entry.2 ≤ limit) : row.maxScore ≤ limit := by
  induction row with
  | nil => exact Nat.zero_le _
  | cons first rest ih =>
      exact max_le (cap first (by simp)) (ih fun entry member =>
        cap entry (List.mem_cons_of_mem _ member))

def GapScores.window (row : GapScores) (b d : ℕ) : GapScores :=
  (row.dropWhile fun entry => decide (d + b < entry.1)).takeWhile
    fun entry => decide (d ≤ entry.1 + b)

theorem GapScores.mem_window {row : GapScores} (sorted : row.descending)
    {entry : ℕ × ℕ} {b d : ℕ} :
    entry ∈ row.window b d ↔ entry ∈ row ∧ entry.1 ≤ d + b ∧ d ≤ entry.1 + b := by
  induction row with
  | nil => simp [window]
  | cons first rest ih =>
      have order := List.pairwise_cons.mp sorted
      by_cases tooHigh : d + b < first.1
      · rw [window, List.dropWhile_cons]
        simp only [decide_eq_true_eq, tooHigh, ↓reduceIte]
        change entry ∈ GapScores.window rest b d ↔
          entry ∈ first :: rest ∧ entry.1 ≤ d + b ∧ d ≤ entry.1 + b
        rw [ih order.2]
        constructor
        · rintro ⟨member, high, low⟩
          exact ⟨List.mem_cons_of_mem _ member, high, low⟩
        · rintro ⟨member, high, low⟩
          rcases List.mem_cons.mp member with rfl | member
          · omega
          · exact ⟨member, high, low⟩
      · by_cases wideEnough : d ≤ first.1 + b
        · have noDrop : rest.dropWhile (fun a => decide (d + b < a.1)) = rest := by
            cases rest with
            | nil => rfl
            | cons second tail =>
                have below := order.1 second (by simp)
                have notHigh : ¬ d + b < second.1 := by omega
                simp [notHigh]
          have tailWindow : GapScores.window rest b d =
              rest.takeWhile (fun a => decide (d ≤ a.1 + b)) := by
            rw [window, noDrop]
          rw [window, List.dropWhile_cons]
          simp only [decide_eq_true_eq, tooHigh, ↓reduceIte, List.takeWhile_cons, wideEnough,
            List.mem_cons]
          rw [← tailWindow, ih order.2]
          constructor
          · rintro (rfl | ⟨member, high, low⟩)
            · exact ⟨Or.inl rfl, by omega, wideEnough⟩
            · exact ⟨Or.inr member, high, low⟩
          · rintro ⟨rfl | member, high, low⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨member, high, low⟩
        · rw [window, List.dropWhile_cons]
          simp only [decide_eq_true_eq, tooHigh, ↓reduceIte, List.takeWhile_cons, wideEnough,
            List.not_mem_nil, false_iff]
          rintro ⟨member, _, low⟩
          rcases List.mem_cons.mp member with rfl | member
          · exact wideEnough low
          · have below := order.1 entry member
            omega

theorem GapScores.window_maxScore_le_iff {row : GapScores} (sorted : row.descending)
    {b d limit : ℕ} :
    (row.window b d).maxScore ≤ limit ↔
      ∀ entry ∈ row, entry.1 ≤ d + b → d ≤ entry.1 + b → entry.2 ≤ limit := by
  constructor
  · intro cap entry member high low
    exact (score_le_maxScore ((mem_window sorted).2 ⟨member, high, low⟩)).trans cap
  · intro cap
    apply maxScore_le
    intro entry member
    obtain ⟨inRow, high, low⟩ := (mem_window sorted).1 member
    exact cap entry inRow high low

def GapScores.scoreAt (row : GapScores) (gap : ℕ) : ℕ :=
  GapScores.maxScore (row.filter fun entry => decide (entry.1 = gap))

theorem GapScores.scoreAt_le_window {row : GapScores} (sorted : row.descending)
    {b d gap : ℕ} (high : gap ≤ d + b) (low : d ≤ gap + b) :
    row.scoreAt gap ≤ (row.window b d).maxScore := by
  apply maxScore_le
  intro entry member
  obtain ⟨inRow, hasGap⟩ := List.mem_filter.mp member
  have eq : entry.1 = gap := of_decide_eq_true hasGap
  exact score_le_maxScore ((mem_window sorted).2 ⟨inRow, eq ▸ high, eq ▸ low⟩)

def primeChainRowRank (rows : ℕ → GapScores) (p q : ℕ) : Option ℕ :=
  if p < q then
    let score := (rows q).scoreAt (q - p)
    if score = 0 then none else some score
  else none

theorem primeChain_length_le_of_window_certificate (b upper : ℕ)
    (rows : ℕ → GapScores) (sorted : ∀ q, (rows q).descending)
    (initial : 2 ≤ (rows 3).scoreAt 1)
    (step : ∀ q d, 0 < d → Nat.Prime (q + d) →
      let incoming := ((rows q).window b d).maxScore
      0 < incoming → incoming + 1 ≤ (rows (q + d)).scoreAt d)
    (bounded : ∀ q, (rows q).maxScore ≤ upper)
    {xs : List ℕ} (valid : chain181437 b xs) : xs.length ≤ upper := by
  apply primeChain_length_le_of_frontier_certificate b upper (primeChainRowRank rows)
  · exact ⟨(rows 3).scoreAt 1, by
      simp [primeChainRowRank, show (rows 3).scoreAt 1 ≠ 0 by omega], initial⟩
  · intro p q k r previous transition
    obtain ⟨inc, prime, lower, upperR⟩ := transition
    by_cases pq : p < q
    · let score := (rows q).scoreAt (q - p)
      have scoreNonzero : score ≠ 0 := by
        intro zero
        simp [primeChainRowRank, pq, show (rows q).scoreAt (q - p) = 0 from zero] at previous
      have scoreEq : score = k := by
        simpa [primeChainRowRank, pq, show (rows q).scoreAt (q - p) ≠ 0 from scoreNonzero]
          using previous
      let d := r - q
      have rEq : q + d = r := by dsimp [d]; omega
      have pos : 0 < d := by dsimp [d]; omega
      have leftBound : 2*q-p-b ≤ r := (le_max_right _ _).trans lower
      have high : q - p ≤ d + b := by dsimp [d]; omega
      have low : d ≤ q - p + b := by dsimp [d]; omega
      have covers := GapScores.scoreAt_le_window (sorted q) high low
      have windowPos : 0 < ((rows q).window b d).maxScore := by omega
      have nextScore := step q d pos (rEq ▸ prime) windowPos
      rw [rEq] at nextScore
      change ((rows q).window b d).maxScore + 1 ≤ (rows r).scoreAt d at nextScore
      have nextNonzero : (rows r).scoreAt d ≠ 0 := by omega
      refine ⟨(rows r).scoreAt d, ?_, by omega⟩
      simp [primeChainRowRank, inc, d, nextNonzero]
    · simp [primeChainRowRank, pq] at previous
  · intro p q k found
    by_cases pq : p < q
    · by_cases empty : (rows q).scoreAt (q-p) = 0
      · simp [primeChainRowRank, pq, empty] at found
      · have eq : (rows q).scoreAt (q-p) = k := by simpa [primeChainRowRank, pq, empty] using found
        rw [← eq]
        refine le_trans ?_ (bounded q)
        apply GapScores.maxScore_le
        intro entry member
        exact GapScores.score_le_maxScore (List.mem_filter.mp member).1
    · simp [primeChainRowRank, pq] at found
  · exact valid

-- At d = 13, the low endpoint 1 is included and supplies the maximum.
example : GapScores.maxScore (GapScores.window [(28, 71), (25, 6), (24, 9), (8, 31), (1, 44)] 12 13)
    = 44 := by decide

-- At d = 14 the same entry falls outside the window, but the entry at 26 is included.
example : GapScores.window [(28, 71), (26, 6), (24, 9), (8, 31), (1, 44)] 12 14 =
    [(26, 6), (24, 9), (8, 31)] := by decide

#print axioms primeChain_length_le_of_window_certificate
