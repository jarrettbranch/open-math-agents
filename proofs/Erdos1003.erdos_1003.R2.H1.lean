import OMAReductions.R_Erdos1003_erdos_1003_R2

-- Step Erdos1003.erdos_1003.R2.H1: n = 1: phi 1 = phi 2 = 1.

open Nat in
theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R2.H1 := by
  exact ⟨1, by simp [Nat.totient_two]⟩
