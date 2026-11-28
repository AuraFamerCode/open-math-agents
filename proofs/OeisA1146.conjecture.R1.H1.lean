import OMAReductions.R_OeisA1146_conjecture_R1

/-!
# H1 of `OeisA1146.conjecture`: the powers of two among the indices

`2 ^ a - 1` divides `2 ^ b - 1` exactly when `a` divides `b` (the lemma `OMA.Hasler.mersenneIff`
of the reduction).  Since `(2 ^ m) ^ 4 - 1 = 2 ^ (4 * m) - 1`, the divisibility in the statement
becomes `4 * m ∣ 2 ^ m`, and that holds exactly for `m = 2 ^ t` with `t ≥ 2`: such an `m` makes
`4 * m = 2 ^ (t + 2)` a power of two whose exponent is at most `2 ^ t`, and conversely a divisor of
`2 ^ m` equal to `4 * m` is a power of two, so `m` is one too, with exponent at least `2` because
`m = 1` and `m = 2` fail.
-/

theorem OMA.solution : OMA.R_OeisA1146_conjecture_R1.H1 := by
  intro m
  have key : (2 ^ m) ^ 4 = 2 ^ (4 * m) := by
    rw [← pow_mul, Nat.mul_comm]
  rw [key, OMA.Hasler.mersenneIff]
  constructor
  · -- `4 * m` is a power of two, so `m` is one too, with exponent at least `2`.
    intro h
    rcases eq_or_ne m 0 with rfl | hm0
    · simp at h
    · obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two (i := 4 * m)).mp h
      have hk2 : 2 ≤ k := by
        have hd : 2 ^ 2 ∣ 2 ^ k := by
          rw [← hk, show (2 : ℕ) ^ 2 = 4 by norm_num]
          exact dvd_mul_right 4 m
        exact (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp hd
      have hpow : 2 ^ k = 2 ^ (k - 2) * 4 := by
        conv_lhs => rw [← Nat.sub_add_cancel hk2]
        rw [pow_add]
        norm_num
      have hm : m = 2 ^ (k - 2) := by
        have h' : m * 4 = 2 ^ (k - 2) * 4 := by
          rw [mul_comm m 4, hk, hpow]
        exact Nat.eq_of_mul_eq_mul_right (by norm_num) h'
      have hk4 : 2 ≤ k - 2 := by
        rcases Nat.lt_or_ge (k - 2) 2 with hlt | hge
        · have hk3 : k = 2 ∨ k = 3 := by omega
          rcases hk3 with rfl | rfl
          · norm_num at hm
            rw [hm] at h
            norm_num at h
          · norm_num at hm
            rw [hm] at h
            norm_num at h
        · exact hge
      exact ⟨k - 2, hk4, hm⟩
  · -- `m = 2 ^ t` with `t ≥ 2`: then `4 * m = 2 ^ (t + 2)` divides `2 ^ m`.
    rintro ⟨t, ht, rfl⟩
    have h4 : 4 * 2 ^ t = 2 ^ (t + 2) := by
      rw [pow_add]
      ring
    rw [h4, Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)]
    exact OeisA1146.n_add_two_le_two_pow t ht
