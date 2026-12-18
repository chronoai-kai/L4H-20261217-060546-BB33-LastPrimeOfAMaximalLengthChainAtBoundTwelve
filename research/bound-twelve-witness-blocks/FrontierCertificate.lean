import Target
import Mathlib

def primeChainTransition (b p q r : ℕ) : Prop :=
  q < r ∧ Nat.Prime r ∧ max (q+1) (2*q-p-b) ≤ r ∧ r ≤ 2*q+b-p

theorem primeChain_getD_prime {b : ℕ} {xs : List ℕ} (valid : chain181437 b xs)
    {i : ℕ} (inRange : i < xs.length) : Nat.Prime (xs.getD i 0) := by
  rw [List.getD_eq_getElem _ _ inRange]
  exact valid.2.1 _ (List.getElem_mem inRange)

theorem primeChain_transition {b : ℕ} {xs : List ℕ} (valid : chain181437 b xs)
    {i : ℕ} (inRange : i+2 < xs.length) :
    primeChainTransition b (xs.getD i 0) (xs.getD (i+1) 0) (xs.getD (i+2) 0) := by
  obtain ⟨upper, lower⟩ := valid.2.2.2 i inRange
  have increases : xs.getD (i+1) 0 < xs.getD (i+2) 0 := by
    simpa only [Nat.add_assoc] using valid.2.2.1 (i+1) (by omega : i+1+1 < xs.length)
  refine ⟨increases, primeChain_getD_prime valid inRange, ?_, ?_⟩ <;> omega

theorem primeChain_length_le_of_frontier_certificate (b upper : ℕ)
    (rank : ℕ → ℕ → Option ℕ)
    (initial : ∃ k, rank 2 3 = some k ∧ 2 ≤ k)
    (next : ∀ {p q k r}, rank p q = some k → primeChainTransition b p q r →
      ∃ l, rank q r = some l ∧ k + 1 ≤ l)
    (bounded : ∀ {p q k}, rank p q = some k → k ≤ upper)
    {xs : List ℕ} (valid : chain181437 b xs) : xs.length ≤ upper := by
  have every : ∀ i, i+1 < xs.length →
      ∃ k, rank (xs.getD i 0) (xs.getD (i+1) 0) = some k ∧ i+2 ≤ k := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨tail,rfl⟩ := valid.1
      exact initial
    | succ i ih =>
      intro inRange
      obtain ⟨k, atPair, growth⟩ := ih (by omega)
      obtain ⟨l, nextPair, le⟩ := next atPair (primeChain_transition valid inRange)
      exact ⟨l, nextPair, by omega⟩
  have existsPair : 2 ≤ xs.length := by
    obtain ⟨tail,rfl⟩ := valid.1
    simp
  obtain ⟨k,hk,hk'⟩ := every (xs.length-2) (by omega)
  exact (show xs.length ≤ k by omega).trans (bounded hk)

#print axioms primeChain_length_le_of_frontier_certificate

theorem primeChain_bound_one_length_le_four {xs : List ℕ}
    (valid : chain181437 1 xs) : xs.length ≤ 4 := by
  by_contra! long
  obtain ⟨rest, rfl⟩ := valid.1
  have at2 := primeChain_transition valid (i := 0) (by omega)
  have prime2 := at2.2.1
  have first : (2 :: 3 :: rest).getD 2 0 = 5 := by
    change Nat.Prime ((2 :: 3 :: rest).getD 2 0) at prime2
    have min := at2.1
    have max := at2.2.2.2
    change 3 < (2 :: 3 :: rest).getD 2 0 at min
    change (2 :: 3 :: rest).getD 2 0 ≤ 5 at max
    by_contra! h
    have eq : (2 :: 3 :: rest).getD 2 0 = 4 := by omega
    rw [eq] at prime2
    exact (by decide : ¬Nat.Prime 4) prime2
  have at3 := primeChain_transition valid (i := 1) (by omega)
  change primeChainTransition 1 3 ((2 :: 3 :: rest).getD 2 0)
    ((2 :: 3 :: rest).getD 3 0) at at3
  rw [first] at at3
  have second : (2 :: 3 :: rest).getD 3 0 = 7 := by
    obtain ⟨inc, prime, _, upper⟩ := at3
    change 5 < (2 :: 3 :: rest).getD 3 0 at inc
    change (2 :: 3 :: rest).getD 3 0 ≤ 8 at upper
    have casesOf : (2 :: 3 :: rest).getD 3 0 = 6 ∨
        (2 :: 3 :: rest).getD 3 0 = 7 ∨ (2 :: 3 :: rest).getD 3 0 = 8 := by omega
    rcases casesOf with h | h | h
    · rw [h] at prime
      exact ((by decide : ¬Nat.Prime 6) prime).elim
    · exact h
    · rw [h] at prime
      exact ((by decide : ¬Nat.Prime 8) prime).elim
  have at4 := primeChain_transition valid (i := 2) (by omega)
  change primeChainTransition 1 ((2 :: 3 :: rest).getD 2 0)
    ((2 :: 3 :: rest).getD 3 0) ((2 :: 3 :: rest).getD 4 0) at at4
  rw [first, second] at at4
  obtain ⟨inc, prime, _, upper⟩ := at4
  change 7 < (2 :: 3 :: rest).getD 4 0 at inc
  change (2 :: 3 :: rest).getD 4 0 ≤ 10 at upper
  have casesOf : (2 :: 3 :: rest).getD 4 0 = 8 ∨
      (2 :: 3 :: rest).getD 4 0 = 9 ∨ (2 :: 3 :: rest).getD 4 0 = 10 := by omega
  rcases casesOf with h | h | h
  · rw [h] at prime
    exact (by decide : ¬Nat.Prime 8) prime
  · rw [h] at prime
    exact (by decide : ¬Nat.Prime 9) prime
  · rw [h] at prime
    exact (by decide : ¬Nat.Prime 10) prime

#print axioms primeChain_bound_one_length_le_four
