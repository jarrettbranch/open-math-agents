import OMAReductions.R_Erdos972_erdos_972_R2

-- Step Erdos972.erdos_972.R2.H2: take T = S: q <= alpha p < q + 1 means q is the floor of alpha p, so p is in primeSet.

theorem OMA.solution : OMA.R_Erdos972_erdos_972_R2.H2 := by
  intro h1 α hα hirr
  obtain ⟨S, hS, h⟩ := h1 α hα hirr
  refine ⟨S, hS, ?_⟩
  intro pq hpq
  obtain ⟨hp, hq, hle, hlt⟩ := h pq hpq
  have hfl : ⌊α * pq.1⌋₊ = pq.2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨hle, hlt⟩
  refine ⟨⟨hp, ?_⟩, hfl.symm⟩
  rw [hfl]; exact hq
