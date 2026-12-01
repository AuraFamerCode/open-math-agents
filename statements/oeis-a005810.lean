import Mathlib

/-!
# A005810: a(n) = binomial(4n,n)

Source: https://oeis.org/A005810
Credit: @AuraFamerCode

The sequence begins 1, 4, 28, 220, 1820, 15504, 134596, ... The entry records, from Gary Detlefs
(3 Apr 2013), the conjecture that a(n) = 4 (mod n^3) if and only if n is prime. The forward direction
at a prime is a known generalization of Wolstenholme's theorem (Peter Bala, 28 Dec 2014); what is
conjectured is the converse, that no composite n satisfies the congruence.

The claim is stated for n > 1: at n = 1 the modulus is 1 and the congruence holds trivially, which is
the one case the entry does not intend (it says "iff n is prime").

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays sorry. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a005810

/-- A005810's conjecture (Gary Detlefs): for `n > 1`, `binomial(4n,n) ≡ 4 (mod n^3)` if and only if
`n` is prime. -/
theorem main :
    ∀ n : ℕ, 1 < n → ((Nat.choose (4 * n) n : ℤ) ≡ 4 [ZMOD (n : ℤ) ^ 3] ↔ n.Prime) := by
  sorry

end OMA.S_oeis_a005810
