import Mathlib

/-!
# A002981: numbers k such that k! + 1 is prime

Source: https://oeis.org/A002981
Credit: @AuraFamerCode

The sequence begins 0, 1, 2, 3, 11, 27, 37, 41, 73, 77, 116, 154, 320, 340, 399, 427, ...
The entry records a conjecture of Mohammed Bouayoun (3 Mar 2004): for n > 2, if n! + 1 is prime then
(n + 1)! + 1 is not prime. It says, in other words, that factorial primes do not come in pairs above
n = 2. (The entry also notes the easy converse direction that follows from Wilson's theorem: if
n + 1 is prime then n + 1 divides n! + 1.)

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays sorry. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a002981

/-- A002981's recorded conjecture (Mohammed Bouayoun): for `n > 2`, if `n! + 1` is prime then
`(n + 1)! + 1` is not prime. -/
theorem main :
    ∀ n : ℕ, 2 < n → (Nat.factorial n + 1).Prime → ¬ (Nat.factorial (n + 1) + 1).Prime := by
  sorry

end OMA.S_oeis_a002981
