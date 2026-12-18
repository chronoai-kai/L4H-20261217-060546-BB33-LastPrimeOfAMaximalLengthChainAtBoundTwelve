import FrontierCertificate
import LucasCertificate

def chainSegment (bound : ℕ) : ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | p, q, r :: rest => primeChainTransition bound p q r ∧ chainSegment bound q r rest

def chainSegmentEnd (p q : ℕ) (entries : List ℕ) : ℕ × ℕ :=
  entries.foldl (fun pair r => (pair.2, r)) (p,q)

theorem chainSegment_append {bound p q : ℕ} {left right : List ℕ}
    (start : chainSegment bound p q left)
    (finish : chainSegment bound (chainSegmentEnd p q left).1 (chainSegmentEnd p q left).2 right) :
    chainSegment bound p q (left ++ right) := by
  induction left generalizing p q with
  | nil => exact finish
  | cons r rest ih => exact ⟨start.1, ih start.2 finish⟩

private theorem chainSegment_indexed {bound p q : ℕ} {entries : List ℕ}
    (valid : chainSegment bound p q entries) (i : ℕ) (inside : i+2 < (p :: q :: entries).length) :
    primeChainTransition bound ((p :: q :: entries).getD i 0)
      ((p :: q :: entries).getD (i+1) 0) ((p :: q :: entries).getD (i+2) 0) := by
  induction entries generalizing p q i with
  | nil => simp at inside
  | cons r rest ih =>
    cases i with
    | zero => exact valid.1
    | succ i => exact ih valid.2 i (by simpa using inside)

theorem chain181437_of_chainSegment {bound : ℕ} {entries : List ℕ}
    (valid : chainSegment bound 2 3 entries) : chain181437 bound (2 :: 3 :: entries) := by
  refine ⟨⟨entries, rfl⟩, ?_, ?_, ?_⟩
  · intro p mem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    rw [← List.getD_eq_getElem _ 0 hi]
    rcases i with (_ | _ | i)
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact (chainSegment_indexed valid i hi).2.1
  · intro i hi
    cases i with
    | zero => exact (by decide : 2 < 3)
    | succ i => exact (chainSegment_indexed valid i (by omega)).1
  · intro i hi
    obtain ⟨inc, prime, lo, up⟩ := chainSegment_indexed valid i hi
    constructor <;> omega

def checkChainSegment (bound : ℕ) : ℕ → ℕ → List PrimeChainPratt → Bool
  | _, _, [] => true
  | p, q, certificate :: rest =>
    let r := certificate.value
    (certificate.check && decide (q < r ∧ max (q+1) (2*q-p-bound) ≤ r ∧ r ≤ 2*q+bound-p)) &&
      checkChainSegment bound q r rest

theorem chainSegment_of_check {bound p q : ℕ} {certificates : List PrimeChainPratt}
    (verified : checkChainSegment bound p q certificates = true) :
    chainSegment bound p q (certificates.map PrimeChainPratt.value) := by
  induction certificates generalizing p q with
  | nil => trivial
  | cons certificate rest ih =>
    have ⟨step, next⟩ := Bool.and_eq_true_iff.mp verified
    have ⟨prime, inequalities⟩ := Bool.and_eq_true_iff.mp step
    obtain ⟨inc, lower, upper⟩ := of_decide_eq_true inequalities
    exact ⟨⟨inc, certificate.sound prime, lower, upper⟩, ih next⟩

#print axioms chainSegment_append
#print axioms chain181437_of_chainSegment
#print axioms chainSegment_of_check
