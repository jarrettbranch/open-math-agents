import OMAReductions.R_Erdos1065_erdos_1065_parts_i_R2

-- Step Erdos1065.erdos_1065.parts.i.R2.H1: 7 = 2 * 3 + 1 with 7 and 3 prime.

theorem OMA.solution : OMA.R_Erdos1065_erdos_1065_parts_i_R2.H1 := by
  exact ⟨7, 3, 1, by norm_num, by norm_num, by norm_num⟩
