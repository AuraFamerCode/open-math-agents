import Mathlib

/-!
# A003500: a(n) = 4*a(n-1) - a(n-2) with a(0) = 2, a(1) = 4

Source: https://oeis.org/A003500
Credit: @AuraFamerCode

The sequence is 2, 4, 14, 52, 194, 724, 2702, … (the middle side lengths of the almost-equilateral
Heronian triangles). The entry records, from Charles R Greathouse IV (13 Apr 2010), a theorem of
Tsumura: for prime `p`, `a(p)` is composite — contrary to a conjecture of Juricevic.

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a003500

/-- A003500: `a(n) = 4 * a(n - 1) - a(n - 2)` with `a(0) = 2` and `a(1) = 4`. -/
def a : ℕ → ℤ
  | 0 => 2
  | 1 => 4
  | n + 2 => 4 * a (n + 1) - a n

/-- A003500's recorded result (Tsumura): for every prime `p`, `a(p)` is composite, that is, a product
of two integers both greater than one. -/
theorem main : ∀ p : ℕ, p.Prime → ∃ m n : ℤ, 1 < m ∧ 1 < n ∧ a p = m * n := by
  sorry

end OMA.S_oeis_a003500
