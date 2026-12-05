import OMAReductions.R_OeisA114362_conjecture1_R1

-- Step OeisA114362.conjecture1.R1.H2: Mathlib riemannZeta_two_mul_nat gives the Bernoulli formula; the rational factor is nonzero because zeta does not vanish for re s > 1.

theorem OMA.solution : OMA.R_OeisA114362_conjecture1_R1.H2 := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hz := riemannZeta_two_mul_nat hn0
  refine ⟨(-1) ^ (n + 1) * 2 ^ (2 * n - 1) * bernoulli (2 * n) / ((2 * n).factorial : ℚ), ?_, ?_⟩
  · intro hc
    have hne : riemannZeta (2 * n : ℂ) ≠ 0 :=
      riemannZeta_ne_zero_of_one_lt_re (by simp; norm_cast; omega)
    apply hne
    rw [hz]
    have this := congrArg (fun x : ℚ => (x : ℂ)) hc
    simp only [Rat.cast_zero] at this
    push_cast at this
    rw [show (-1 : ℂ) ^ (n + 1) * 2 ^ (2 * n - 1) * (Real.pi : ℂ) ^ (2 * n) * (bernoulli (2 * n) : ℂ)
        / ((2 * n).factorial : ℂ) = ((-1) ^ (n + 1) * 2 ^ (2 * n - 1) * (bernoulli (2 * n) : ℂ)
        / ((2 * n).factorial : ℂ)) * (Real.pi : ℂ) ^ (2 * n) by ring, this, zero_mul]
  · rw [hz]
    push_cast
    ring
