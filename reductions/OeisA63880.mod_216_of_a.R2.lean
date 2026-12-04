import FormalConjectures.OEIS.«63880»

-- Reduction OeisA63880.mod_216_of_a.R2 of All members of A063880 satisfy n ≡ 108 mod 216
-- Credit: @AuraFamerCode
open OeisA63880
open scoped ArithmeticFunction.sigma

/-!
# The 216-congruence, split by the Chinese remainder theorem

`216 = 8 * 27` with coprime factors, and `108` is the unique class modulo `216` that is
`4` modulo `8` and `0` modulo `27`.  So the target splits into its 2-adic and 3-adic halves,
each a statement about every term of A063880 alone.

Why this split is not a bookkeeping step: write `n = 3 ^ a * s` with `3 ∤ s`.  The equation
`σ n = 2 * usigma n` becomes `σ s / usigma s = 10 * (1 + 3 ^ a) / (7 * σ (3 ^ a))`, whose right
side is `10 / 7` for `a = 0, 1`, `100 / 91` for `a = 2` and `1` for `a = 3`, and negative for
`a ≥ 4`.  Since `usigma s ≤ σ s` always, `a ≥ 4` is impossible; `a = 3` forces `σ s = usigma s`,
i.e. `s` squarefree, hence `27 ∣ n`.  H1 asks only for the leftover `a < 3` cases, and H2 is the
separate statement about the power of two in `n`.
-/

namespace OMA.R_OeisA63880_mod_216_of_a_R2

/-- The 3-adic half: every term of A063880 is divisible by `27`. -/
def H1 : Prop := ∀ n : ℕ, A n → 27 ∣ n

/-- The 2-adic half: every term of A063880 is `4` times an odd number. -/
def H2 : Prop := ∀ n : ℕ, A n → n % 8 = 4

theorem main : H1 → H2 → type_of% @OeisA63880.mod_216_of_a := by
  intro h1 h2 n hn
  have h27 := h1 n hn
  have h8 := h2 n hn
  omega

end OMA.R_OeisA63880_mod_216_of_a_R2
