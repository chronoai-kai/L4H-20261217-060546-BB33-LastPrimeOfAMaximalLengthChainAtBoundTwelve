import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic

def primeChainPowMod (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | k+1, e =>
    let half := primeChainPowMod p a k (e / 2)
    if e % 2 = 0 then (half * half) % p
    else (half * half * a) % p

theorem primeChainPowMod_cast (p a fuel e : ℕ) (range : e < 2 ^ fuel) :
    (primeChainPowMod p a fuel e : ZMod p) = (a : ZMod p) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have eq : e = 0 := by simpa using (show e < 2^0 from range)
    simp [eq, primeChainPowMod, ZMod.natCast_mod]
  | succ fuel ih =>
    have halfLt : e / 2 < 2 ^ fuel := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
      (by simpa [pow_succ] using range)
    rw [primeChainPowMod]
    by_cases even : e % 2 = 0
    · rw [ite_eq_left even, ZMod.natCast_mod, Nat.cast_mul, ih _ halfLt, ← pow_add]
      congr 1
      omega
    · rw [ite_eq_right even, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih _ halfLt, ← pow_add,
        ← pow_succ]
      congr 1
      omega

theorem primeChainPowMod_lt (p a fuel e : ℕ) (positive : 0 < p) :
    primeChainPowMod p a fuel e < p := by
  cases fuel with
  | zero => exact Nat.mod_lt _ positive
  | succ k =>
    rw [primeChainPowMod]
    split <;> exact Nat.mod_lt _ positive

def primeChainLucasCheck (p a : ℕ) (factors : List ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 2^31 ∧ factors.prod = p-1) &&
    (primeChainPowMod p a 31 (p-1) == 1) &&
    factors.all (fun q => primeChainPowMod p a 31 ((p-1)/q) != 1)

private theorem prime_dvd_list_prod {p : ℕ} (hp : Nat.Prime p) {factors : List ℕ}
    (allPrimes : ∀ q ∈ factors, Nat.Prime q) (divides : p ∣ factors.prod) : p ∈ factors := by
  induction factors with
  | nil =>
    simp only [List.prod_nil] at divides
    exact False.elim (hp.not_dvd_one divides)
  | cons f fs ih =>
    rw [List.prod_cons] at divides
    rcases hp.dvd_mul.mp divides with head | tail
    · have hf := allPrimes f (List.mem_cons_self)
      rcases hf.eq_one_or_self_of_dvd p head with one | eq
      · exact False.elim (hp.ne_one one)
      · exact List.mem_cons.mpr (Or.inl eq)
    · exact List.mem_cons.mpr (Or.inr (ih (fun q hq => allPrimes q (List.mem_cons_of_mem _ hq)) tail))

theorem primeChainLucasCheck_sound {p a : ℕ} {factors : List ℕ}
    (allPrimes : ∀ q ∈ factors, Nat.Prime q)
    (verified : primeChainLucasCheck p a factors = true) : Nat.Prime p := by
  simp only [primeChainLucasCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, bne_iff_ne] at verified
  obtain ⟨⟨⟨small, large, product⟩, full⟩, rest⟩ := verified
  have range : p-1 < 2^31 := by omega
  apply lucas_primality p (a : ZMod p)
  · rw [← primeChainPowMod_cast p a 31 (p-1) range, full, Nat.cast_one]
  · intro q hq hdiv contradiction
    have membership := prime_dvd_list_prod hq allPrimes (product.symm ▸ hdiv)
    have range' := (Nat.div_le_self (p-1) q).trans_lt range
    have nontrivial := rest q membership
    rw [← primeChainPowMod_cast p a 31 ((p-1)/q) range'] at contradiction
    have value := congrArg ZMod.val contradiction
    rw [ZMod.val_natCast_of_lt (primeChainPowMod_lt _ _ _ _ (by omega)),
      ZMod.val_one'' (by omega)] at value
    exact nontrivial value

#print axioms primeChainLucasCheck_sound


inductive PrimeChainPratt where
  | node (value base : ℕ) (factors : List PrimeChainPratt)

def PrimeChainPratt.value : PrimeChainPratt → ℕ
  | .node p _ _ => p

def PrimeChainPratt.checkWithFuel : ℕ → PrimeChainPratt → Bool
  | 0, _ => false
  | fuel+1, .node p a fs =>
    primeChainLucasCheck p a (fs.map value) && fs.all (checkWithFuel fuel)

def PrimeChainPratt.check (certificate : PrimeChainPratt) : Bool :=
  certificate.checkWithFuel 32

private theorem PrimeChainPratt.soundWithFuel (fuel : ℕ) (certificate : PrimeChainPratt)
    (valid : certificate.checkWithFuel fuel = true) : Nat.Prime certificate.value := by
  induction fuel generalizing certificate with
  | zero => simp [checkWithFuel] at valid
  | succ fuel ih =>
    cases certificate with
    | node p a fs =>
      simp only [checkWithFuel, Bool.and_eq_true, List.all_eq_true] at valid
      apply primeChainLucasCheck_sound _ valid.1
      intro q hq
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
      exact ih f (valid.2 f hf)

theorem PrimeChainPratt.sound (certificate : PrimeChainPratt) (valid : certificate.check = true) :
    Nat.Prime certificate.value :=
  soundWithFuel 32 certificate valid

#print axioms PrimeChainPratt.sound
