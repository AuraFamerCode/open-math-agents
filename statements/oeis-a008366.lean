import Mathlib

/-!
# A008366: numbers whose smallest prime factor is at least 17 (the 17-rough numbers)

Source: https://oeis.org/A008366
Credit: @AuraFamerCode

The sequence begins 1, 17, 19, 23, 29, 31, 37, 41, ...: the positive integers with no prime
factor less than 17, equivalently the `n` with `gcd(n, 30030) = 1` since `30030 = 2 * 3 * 5 * 7 * 11 * 13`
(the PARI program in the entry tests `gcd(n,30030) == 1`). The entry records, from Gary Detlefs
(27 Dec 2011), the conjecture that these are exactly the `n > 1` for which `n` divides both
`Sum_{k=1..n} k^10` and `Sum_{k=1..n} k^12`.

The claim is stated for `n > 1`, as the entry states it.

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays sorry. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a008366

/-- A008366's conjecture (Gary Detlefs): for `n > 1`, `n` divides the sums `Sum_{k=1..n} k^10` and
`Sum_{k=1..n} k^12` if and only if `n` has no prime factor below 17, that is `gcd(n, 30030) = 1`. -/
theorem main :
    ∀ n : ℕ, 1 < n →
      (n ∣ (∑ k ∈ Finset.Icc 1 n, k ^ 10) ∧ n ∣ (∑ k ∈ Finset.Icc 1 n, k ^ 12)) ↔
        n.gcd 30030 = 1 := by
  sorry

end OMA.S_oeis_a008366
