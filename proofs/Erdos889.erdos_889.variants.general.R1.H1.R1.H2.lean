import OMAReductions.R_Erdos889_erdos_889_variants_general_R1_H1_R1

-- Step Erdos889.erdos_889.variants.general.R1.H1.R1.H2: C(n+K, K) divides (n+1)(n+2)...(n+K) = (n+1).ascFactorial K, so a prime divisor divides one factor.

theorem OMA.solution : OMA.R_Erdos889_erdos_889_variants_general_R1_H1_R1.H2 := by
  intro n K p hp
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hpp, hd, -⟩ := hp
  have h1 : p ∣ ∏ i ∈ Finset.range K, (n + 1 + i) := by
    rw [← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose]
    exact Dvd.dvd.mul_left hd _
  obtain ⟨i, hi, hdi⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).1 h1
  rw [Finset.mem_range] at hi
  refine ⟨i + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
  rw [Nat.mem_primeFactors]
  exact ⟨hpp, by rwa [show n + (i + 1) = n + 1 + i by ring], by omega⟩
