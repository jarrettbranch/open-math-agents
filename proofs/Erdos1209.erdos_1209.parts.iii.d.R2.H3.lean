import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_d_R2

-- Step Erdos1209.erdos_1209.parts.iii.d.R2.H3: no prime square divides the number, so it is squarefree.

theorem OMA.solution : OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2.H3 := by
  rintro ⟨n, K, hK, h⟩
  refine ⟨n, hK.mono ?_⟩
  intro k hk
  show Squarefree (n + 2 ^ (2 ^ k))
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  exact h k hk p hp (by rw [pow_two]; exact hpp)
