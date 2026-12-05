import OMAReductions.R_Erdos686_erdos_686_variants_four_R1_H2_R1

-- Step Erdos686.erdos_686.variants.four.R1.H2.R1.H2: multiply by k! and compare the descending-factorial products factor by factor.

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_four_R1_H2_R1.H2 := by
  intro k a b hka hab
  have hA := Nat.descFactorial_eq_prod_range a k
  have hB := Nat.descFactorial_eq_prod_range b k
  have fA := Nat.descFactorial_eq_factorial_mul_choose a k
  have fB := Nat.descFactorial_eq_factorial_mul_choose b k
  have hf := Nat.factorial_pos k
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hf
    calc k.factorial * (b ^ k * a.choose k) = b ^ k * a.descFactorial k := by rw [fA]; ring
      _ = ∏ i ∈ Finset.range k, (b * (a - i)) := by
          rw [hA, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range k, (a * (b - i)) := by
          apply Finset.prod_le_prod (fun i _ => Nat.zero_le _)
          intro i hi
          rw [Finset.mem_range] at hi
          zify [show i ≤ a by omega, show i ≤ b by omega]
          nlinarith [mul_le_mul_of_nonneg_right (show (a : ℤ) ≤ b by exact_mod_cast hab)
            (show (0 : ℤ) ≤ i by positivity)]
      _ = a ^ k * b.descFactorial k := by
          rw [hB, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ = k.factorial * (a ^ k * b.choose k) := by rw [fB]; ring
  · apply Nat.le_of_mul_le_mul_left _ hf
    calc k.factorial * ((a + 1 - k) ^ k * b.choose k) = (a + 1 - k) ^ k * b.descFactorial k := by
          rw [fB]; ring
      _ = ∏ i ∈ Finset.range k, ((a + 1 - k) * (b - i)) := by
          rw [hB, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range k, ((b + 1 - k) * (a - i)) := by
          apply Finset.prod_le_prod (fun i _ => Nat.zero_le _)
          intro i hi
          rw [Finset.mem_range] at hi
          zify [show k ≤ a + 1 by omega, show k ≤ b + 1 by omega, show i ≤ a by omega,
            show i ≤ b by omega]
          nlinarith [mul_nonneg (show (0 : ℤ) ≤ (b : ℤ) - a by
            have : (a : ℤ) ≤ b := by exact_mod_cast hab
            linarith) (show (0 : ℤ) ≤ (k : ℤ) - 1 - i by
            have : (i : ℤ) + 1 ≤ k := by exact_mod_cast hi
            linarith)]
      _ = (b + 1 - k) ^ k * a.descFactorial k := by
          rw [hA, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ = k.factorial * ((b + 1 - k) ^ k * a.choose k) := by rw [fA]; ring
