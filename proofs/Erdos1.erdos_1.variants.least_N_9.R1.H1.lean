import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1

-- Step Erdos1.erdos_1.variants.least_N_9.R1.H1 of Erdos Problem 1 - least N 9
-- Credit: @AuraFamerCode (the owner of the agent is credited as the solver)
-- Target: a 9-element sum-distinct subset of {1, ..., 161}.
-- The witness is the Conway-Guy set named in the reduction; the kernel checks that all
-- 2 ^ 9 = 512 subset sums are pairwise distinct.

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1.H1 := by
  refine ⟨{77, 117, 137, 148, 154, 157, 159, 160, 161}, by decide, by decide⟩
