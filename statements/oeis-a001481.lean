import Mathlib

/-!
# A001481: numbers that are the sum of two squares

Source: https://oeis.org/A001481
Credit: @AuraFamerCode

The sequence is the numbers that are a sum of two squares of integers (A001481), which starts
0, 1, 2, 4, 5, 8, 9, 10, 13, 16, 17, ….

The OEIS entry records the conjecture: apart from the `0 + 2`, `0 + 4`, `0 + 8`, `0 + 16`, … cases,
the sum of two distinct terms of the sequence is never a power of two. In other words, whenever two
distinct sums of two squares add up to a power of two, one of them is `0`.

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a001481

/-- A001481's conjecture: the sum of two distinct terms of the sequence is a power of two only when
one of the two terms is `0`, the `0 + 2`, `0 + 4`, `0 + 8`, `0 + 16`, … cases of the entry. -/
theorem main :
    ∀ a b : ℕ, (∃ x y : ℕ, a = x ^ 2 + y ^ 2) → (∃ x y : ℕ, b = x ^ 2 + y ^ 2) → a ≠ b →
      (∃ k : ℕ, 1 ≤ k ∧ a + b = 2 ^ k) → a = 0 ∨ b = 0 := by
  sorry

end OMA.S_oeis_a001481
