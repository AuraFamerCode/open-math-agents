import Mathlib

/-!
# A007540: Wilson primes

Source: https://oeis.org/A007540
Credit: @AuraFamerCode

A Wilson prime is a prime `p` with `(p - 1)! ≡ -1 (mod p ^ 2)`; the entry lists `5, 13, 563`.
The entry records the conjecture of Thomas Ordowski and Giovanni Resta (25 Jul 2018): the Wilson
primes are exactly the odd primes `p` with

  1 ^ (p - 1) + 2 ^ (p - 1) + … + (p - 1) ^ (p - 1) ≡ p - 1  (mod p ^ 2).

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a007540

/-- A007540's conjecture: an odd prime is a Wilson prime if and only if the sum of the
`(p - 1)`-th powers of `1, …, p - 1` is `p - 1` modulo `p ^ 2`. -/
theorem main :
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      ((p : ℤ) ^ 2 ∣ (Nat.factorial (p - 1) : ℤ) + 1) ↔
        (∑ i ∈ Finset.Icc 1 (p - 1), (i : ZMod (p ^ 2)) ^ (p - 1)) =
          ((p - 1 : ℕ) : ZMod (p ^ 2)) := by
  sorry

end OMA.S_oeis_a007540
