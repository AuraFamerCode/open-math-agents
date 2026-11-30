import OMAReductions.R_Erdos317_erdos_317_variants_claim2_R1
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Algebra.GCDMonoid.Finset

-- Step Erdos317.erdos_317.variants.claim2.R1.H1: hypothesis H1 of reduction Erdos317.erdos_317.variants.claim2.R1
-- Credit: @AuraFamerCode

/-!
# `lcm (1..m)` changes only at prime powers

If `u` is the least prime power strictly greater than `n`, then `lcm (1..m)` is
constant for `n ≤ m ≤ u - 1`.  This is the plateau used by the reduction.

The only arithmetic input: if `m ≥ 2` is not a prime power and `p ^ k ∣ m` with
`p` prime, then `p ^ k < m` — because `p ^ k = m` would exhibit `m` as a prime
power.  Hence `p ^ k ≤ m - 1`, so `p ^ k` is one of the numbers `1, …, m - 1`
and divides their least common multiple.  The criterion
`Nat.dvd_iff_prime_pow_dvd_dvd` then turns `∀ p k, p ^ k ∣ m → p ^ k ∣ lcm`
into `m ∣ lcm`.
-/

open Finset

namespace Erdos317H1

/-- `lcm (1..m)` gains nothing at a non-prime-power `m ≥ 2`. -/
lemma dvd_lcm_Icc_pred {m : ℕ} (hm : 2 ≤ m) (h : ¬ IsPrimePow m) :
    m ∣ (Icc 1 (m - 1)).lcm id := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  have hle : p ^ k ≤ m := Nat.le_of_dvd (by omega) hpk
  have hlt : p ^ k < m := by
    rcases lt_or_eq_of_le hle with h' | h'
    · exact h'
    · exfalso
      apply h
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0
          rw [pow_zero] at h'
          omega
        · exact h0
      exact (isPrimePow_nat_iff m).mpr ⟨p, k, hp, hk, h'⟩
  have hpos : 0 < p ^ k := pow_pos hp.pos k
  exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

end Erdos317H1

theorem OMA.solution : OMA.R_Erdos317_erdos_317_variants_claim2_R1.H1 := by
  classical
  intro n hn
  -- a prime power larger than `n` exists
  have hex : ∃ u : ℕ, n < u ∧ IsPrimePow u := by
    refine ⟨2 ^ (n + 1), ?_, ?_⟩
    · have h1 : n < 2 ^ n := Nat.lt_two_pow_self
      have h2 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · exact (isPrimePow_nat_iff _).mpr ⟨2, n + 1, Nat.prime_two, by omega, rfl⟩
  set u := Nat.find hex with hu
  have hnu : n < u := by
    rw [hu]; exact (Nat.find_spec hex).1
  have hpu : IsPrimePow u := by
    rw [hu]; exact (Nat.find_spec hex).2
  have hmin : ∀ m, m < u → ¬ (n < m ∧ IsPrimePow m) := by
    intro m hm
    rw [hu] at hm
    exact Nat.find_min hex hm
  refine ⟨u, hnu, hpu, ?_⟩
  -- one step: the lcm does not move from `m` to `m + 1` while `m + 1 < u`
  have step : ∀ m, n ≤ m → m + 1 < u → (Icc 1 (m + 1)).lcm id = (Icc 1 m).lcm id := by
    intro m hnm hmu
    have hgt : n < m + 1 := by omega
    have hnot : ¬ IsPrimePow (m + 1) := fun hc => hmin (m + 1) hmu ⟨hgt, hc⟩
    have hm2 : 2 ≤ m + 1 := by omega
    have hdvd : (m + 1) ∣ (Icc 1 m).lcm id := Erdos317H1.dvd_lcm_Icc_pred hm2 hnot
    have hins : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hins, Finset.lcm_insert]
    have hfix : GCDMonoid.lcm (m + 1) ((Icc 1 m).lcm id) = (Icc 1 m).lcm id :=
      (Nat.lcm_eq_right_iff_dvd (m := m + 1) (n := (Icc 1 m).lcm id)).2 hdvd
    simpa using hfix
  -- iterate the step from `n` up to `u - 1`
  have key : ∀ d : ℕ, n + d ≤ u - 1 → (Icc 1 (n + d)).lcm id = (Icc 1 n).lcm id := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hnd : n + d ≤ u - 1 := by omega
      have hlt : n + d + 1 < u := by omega
      have hstep := step (n + d) (by omega) hlt
      rw [show n + (d + 1) = n + d + 1 by omega, hstep, ih hnd]
  have hd : n + (u - 1 - n) = u - 1 := by omega
  have hfin := key (u - 1 - n) (by omega)
  rw [hd] at hfin
  exact hfin.symm
