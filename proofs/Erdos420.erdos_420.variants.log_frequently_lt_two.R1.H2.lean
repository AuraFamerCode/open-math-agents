import OMAReductions.R_Erdos420_erdos_420_variants_log_frequently_lt_two_R1

/-!
# H2 of `Erdos420.erdos_420.variants.log_frequently_lt_two`

`Erdos420.F f n` is the quotient of the divisor counts of `Nat.factorial (n + ⌊f n⌋₊)` and
`Nat.factorial n`.  A larger value of `f n` gives a larger `⌊f n⌋₊`, hence a larger factorial, and
`Nat.factorial` is monotone for divisibility; the divisor count `σ 0` is monotone under divisibility,
and the denominator `σ 0 (n!)` is positive and does not depend on `f`.  So the quotient is
nondecreasing in the value `f n`.
-/

theorem OMA.solution : OMA.R_Erdos420_erdos_420_variants_log_frequently_lt_two_R1.H2 := by
  intro f g n hfg
  have hfloor : ⌊f n⌋₊ ≤ ⌊g n⌋₊ := Nat.floor_mono hfg
  have hfac : Nat.factorial (n + ⌊f n⌋₊) ∣ Nat.factorial (n + ⌊g n⌋₊) :=
    Nat.factorial_dvd_factorial (Nat.add_le_add_left hfloor n)
  have hsig : ArithmeticFunction.sigma 0 (Nat.factorial (n + ⌊f n⌋₊)) ≤
      ArithmeticFunction.sigma 0 (Nat.factorial (n + ⌊g n⌋₊)) := by
    rw [ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply]
    exact Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.factorial_ne_zero _) hfac)
  have hpos : (0 : ℝ) < (ArithmeticFunction.sigma 0 (Nat.factorial n) : ℝ) := by
    have h : 0 < ArithmeticFunction.sigma 0 (Nat.factorial n) :=
      ArithmeticFunction.sigma_pos 0 (Nat.factorial n) (Nat.factorial_ne_zero n)
    exact_mod_cast h
  rw [Erdos420.F, Erdos420.F]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hsig) hpos.le
