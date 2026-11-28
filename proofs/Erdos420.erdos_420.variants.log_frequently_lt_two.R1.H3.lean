import OMAReductions.R_Erdos420_erdos_420_variants_log_frequently_lt_two_R1

/-!
# H3 of `Erdos420.erdos_420.variants.log_frequently_lt_two`

Writing `A = log m`, `B = log A`, `C = log B`, `D = log C`, the claim is that for every `c > 0` and
all large `m`, `c * A ≤ A * B * D / (9 * C ^ 3)`.

`log x` is little-o of `x ^ (1/4)`, so eventually `C ≤ B ^ (1/4)`, hence `C ^ 3 ≤ B ^ (3/4)`; and
`B ^ (1/4) * B ^ (3/4) = B`. Together with `D ≥ 1` this gives
`c * 9 * C ^ 3 ≤ B ^ (1/4) * B ^ (3/4) = B ≤ B * D` once `9 * c ≤ B ^ (1/4)`, i.e. once
`B ≥ (9 * c) ^ 4`, which holds eventually because `log (log m) → ∞`. Multiplying by `A > 0` and
dividing by `9 * C ^ 3 > 0` gives the statement.
-/

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Erdos420_erdos_420_variants_log_frequently_lt_two_R1.H3 := by
  intro c hc
  have hA : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hB : Tendsto (fun m : ℕ => Real.log (Real.log m)) atTop atTop :=
    Real.tendsto_log_atTop.comp hA
  have hC : Tendsto (fun m : ℕ => Real.log (Real.log (Real.log m))) atTop atTop :=
    Real.tendsto_log_atTop.comp hB
  have hD : Tendsto (fun m : ℕ => Real.log (Real.log (Real.log (Real.log m)))) atTop atTop :=
    Real.tendsto_log_atTop.comp hC
  have eA : ∀ᶠ m : ℕ in atTop, 1 ≤ Real.log m := hA.eventually_ge_atTop 1
  have eB : ∀ᶠ m : ℕ in atTop, max ((9 * c) ^ 4) 1 ≤ Real.log (Real.log m) :=
    hB.eventually_ge_atTop _
  have eC : ∀ᶠ m : ℕ in atTop, 1 ≤ Real.log (Real.log (Real.log m)) :=
    hC.eventually_ge_atTop 1
  have eD : ∀ᶠ m : ℕ in atTop, 1 ≤ Real.log (Real.log (Real.log (Real.log m))) :=
    hD.eventually_ge_atTop 1
  have eCr : ∀ᶠ m : ℕ in atTop,
      Real.log (Real.log (Real.log m)) ≤ (Real.log (Real.log m)) ^ (1 / 4 : ℝ) := by
    have h : (fun m : ℕ => Real.log (Real.log (Real.log m))) =o[atTop]
        fun m : ℕ => (Real.log (Real.log m)) ^ (1 / 4 : ℝ) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp_tendsto hB
    filter_upwards [(Asymptotics.isLittleO_iff.mp h) (one_pos (α := ℝ)), eB] with m hm hBm
    have hBpos : (0 : ℝ) < Real.log (Real.log m) :=
      lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hBm)
    have hm' : ‖Real.log (Real.log (Real.log m))‖ ≤
        1 * ‖(Real.log (Real.log m)) ^ (1 / 4 : ℝ)‖ := hm
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hBpos.le _), one_mul] at hm'
    exact (le_abs_self _).trans hm'
  filter_upwards [eA, eB, eC, eD, eCr] with m hA1 hB1 hC1 hD1 hCr
  have hA0 : (0 : ℝ) < Real.log m := lt_of_lt_of_le zero_lt_one hA1
  have hB0 : (0 : ℝ) < Real.log (Real.log m) :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hB1)
  have hC0 : (0 : ℝ) < Real.log (Real.log (Real.log m)) := lt_of_lt_of_le zero_lt_one hC1
  -- `C ^ 3 ≤ B ^ (3/4)`
  have hCq : Real.log (Real.log (Real.log m)) ^ 3 ≤ (Real.log (Real.log m)) ^ (3 / 4 : ℝ) := by
    have hmono : Real.log (Real.log (Real.log m)) ^ 3
        ≤ ((Real.log (Real.log m)) ^ (1 / 4 : ℝ)) ^ 3 := pow_le_pow_left₀ hC0.le hCr 3
    have hrw : ((Real.log (Real.log m)) ^ (1 / 4 : ℝ)) ^ 3
        = (Real.log (Real.log m)) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le]
      norm_num
    rwa [hrw] at hmono
  -- `9 * c ≤ B ^ (1/4)`
  have hBq : 9 * c ≤ (Real.log (Real.log m)) ^ (1 / 4 : ℝ) := by
    have h4 : (9 * c) ^ 4 ≤ Real.log (Real.log m) := (le_max_left _ _).trans hB1
    have hroot : ((9 * c) ^ 4 : ℝ) ^ (1 / 4 : ℝ) = 9 * c := by
      rw [← Real.rpow_natCast (9 * c) 4, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 9 * c)]
      norm_num
    have hle := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (9 * c) ^ 4) h4
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [hroot] at hle
  -- the key inequality, without the factor `A`
  have hkey : c * (9 * Real.log (Real.log (Real.log m)) ^ 3)
      ≤ Real.log (Real.log m) * Real.log (Real.log (Real.log (Real.log m))) := by
    have step1 : c * (9 * Real.log (Real.log (Real.log m)) ^ 3)
        ≤ c * (9 * (Real.log (Real.log m)) ^ (3 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hc.le
    have step2 : c * (9 * (Real.log (Real.log m)) ^ (3 / 4 : ℝ))
        ≤ Real.log (Real.log m) := by
      have h2 : c * (9 * (Real.log (Real.log m)) ^ (3 / 4 : ℝ))
          = (9 * c) * (Real.log (Real.log m)) ^ (3 / 4 : ℝ) := by ring
      have h3 : (9 * c) * (Real.log (Real.log m)) ^ (3 / 4 : ℝ)
          ≤ (Real.log (Real.log m)) ^ (1 / 4 : ℝ) * (Real.log (Real.log m)) ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hBq (Real.rpow_nonneg hB0.le _)
      have h4 : (Real.log (Real.log m)) ^ (1 / 4 : ℝ) * (Real.log (Real.log m)) ^ (3 / 4 : ℝ)
          = Real.log (Real.log m) := by
        rw [← Real.rpow_add hB0]
        norm_num
      linarith [h2, h3, h4]
    have step3 : Real.log (Real.log m)
        ≤ Real.log (Real.log m) * Real.log (Real.log (Real.log (Real.log m))) := by
      nlinarith [hB0, hD1]
    linarith [step1, step2, step3]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 9 * Real.log (Real.log (Real.log m)) ^ 3)]
  calc c * Real.log m * (9 * Real.log (Real.log (Real.log m)) ^ 3)
      = (c * (9 * Real.log (Real.log (Real.log m)) ^ 3)) * Real.log m := by ring
    _ ≤ (Real.log (Real.log m) * Real.log (Real.log (Real.log (Real.log m)))) * Real.log m :=
        mul_le_mul_of_nonneg_right hkey hA0.le
    _ = Real.log m * Real.log (Real.log m) * Real.log (Real.log (Real.log (Real.log m))) := by
        ring
