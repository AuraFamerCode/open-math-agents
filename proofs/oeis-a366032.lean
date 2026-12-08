import OMAStatements.S_oeis_a366032

/-! Parent proof assembled from the three proved steps of `oeis-a366032.R1`. -/

open OMA.S_oeis_a366032

/-- Step `oeis-a366032.R1.H1`: terms at parameter `0` would refute Gilbreath. -/
theorem h1_main : ∀ n : ℕ, 3 ≤ n → IsTerm n 0 → ¬ GilbreathConjecture := by
  intro n hn ⟨k, hk, hd⟩ hG
  have hkp : k = primeAt n := by omega
  have hmem := hk.1
  rw [hkp] at hmem
  exact hmem.2.2 (hG n (by omega))

/-- Shared auxiliary identity used by both the minimality and the membership step. -/
theorem a366032_bottom (k : ℕ) :
    OMA.S_oeis_a366032.replacementBottom 3 k = Nat.dist 1 (Nat.dist 3 k) := by
  simp [OMA.S_oeis_a366032.replacementBottom, OMA.S_oeis_a366032.primePrefix,
    OMA.S_oeis_a366032.bottom, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.dist]

/-- The least replacement value at depth `3` is `7` (step `oeis-a366032.R1.H2`). -/
theorem a366032_least : IsLeast (OMA.S_oeis_a366032.replacements 3) 7 := by
  have h2 : OMA.S_oeis_a366032.primeAt (3 - 1) = 3 := by
    simp [OMA.S_oeis_a366032.primeAt, Nat.nth_prime_one_eq_three]
  constructor
  · refine ⟨by rw [h2]; norm_num, by decide, ?_⟩
    rw [a366032_bottom]; decide
  · rintro k ⟨hk1, hk2, hk3⟩
    rw [h2] at hk1
    rw [a366032_bottom] at hk3
    obtain ⟨j, rfl⟩ := hk2
    by_contra hlt
    have : j = 2 := by omega
    subst this
    exact hk3 (by decide)

/-- `3` is a term at parameter `2` (step `oeis-a366032.R1.H3`). -/
theorem h3_main : IsTerm 3 2 := by
  refine ⟨7, a366032_least, ?_⟩
  simp [OMA.S_oeis_a366032.primeAt, Nat.nth_prime_two_eq_five]

theorem OMA.solution : type_of% @OMA.S_oeis_a366032.main :=
  ⟨h1_main, a366032_least, h3_main⟩
