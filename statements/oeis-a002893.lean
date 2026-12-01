import Mathlib

/-!
# A002893: a(n) = Sum_{k=0..n} binomial(n,k)^2 * binomial(2*k,k)

Source: https://oeis.org/A002893
Credit: @AuraFamerCode

The sequence begins 1, 3, 15, 93, 639, 4653, 35169, ... (one of the Apely-like sequences, the row
sums of the squares of the trinomial coefficients). The entry records, from Zhi-Wei Sun (21 Mar 2013):
for each n = 1, 2, 3, ..., the polynomial g_n(x) = Sum_{k=0..n} binomial(n,k)^2 * binomial(2k,k) * x^k
is irreducible over the field of rational numbers.

`g` below is that polynomial over the rationals; its coefficients are the same integers. `Irreducible`
here is irreducibility in Q[X], that is, over the field of rational numbers: a non-unit that is not a
product of two non-units.

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays sorry. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a002893

/-- A002893: `g n` is `Sum_{k=0..n} binomial(n,k)^2 * binomial(2*k,k) * x^k`, written over `ℚ`. -/
noncomputable def g (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (((Nat.choose n k : ℚ) ^ 2) * (Nat.choose (2 * k) k : ℚ)) * Polynomial.X ^ k

/-- A002893's conjecture (Zhi-Wei Sun): for every `n ≥ 1` the polynomial `g n` is irreducible over
the field of rational numbers. -/
theorem main : ∀ n : ℕ, 1 ≤ n → Irreducible (g n) := by
  sorry

end OMA.S_oeis_a002893
