import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Basic

def chain181437 (b : ℕ) (xs : List ℕ) : Prop :=
  (∃ tail, xs = 2 :: 3 :: tail) ∧
  (∀ p ∈ xs, Nat.Prime p) ∧
  (∀ i : ℕ, i+1 < xs.length → xs.getD i 0 < xs.getD (i+1) 0) ∧
  ∀ i : ℕ, i+2 < xs.length →
    xs.getD (i+2) 0 + xs.getD i 0 ≤ 2 * xs.getD (i+1) 0 + b ∧
    2 * xs.getD (i+1) 0 ≤ xs.getD (i+2) 0 + xs.getD i 0 + b

def length181437 (b t : ℕ) : Prop :=
  ∃ xs, chain181437 b xs ∧ xs.length = t

def wishpool_target_prop : Prop :=
  ∃ xs, chain181437 12 xs ∧ xs.length = 2964603 ∧
    xs.getLast? = some 1280522207 ∧ ∀ ys, chain181437 12 ys → ys.length ≤ xs.length
