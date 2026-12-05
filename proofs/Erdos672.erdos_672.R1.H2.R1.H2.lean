import OMAReductions.R_Erdos672_erdos_672_R1_H2_R1

-- Step Erdos672.erdos_672.R1.H2.R1.H2: b = prod over prime factors r of r^(v_r(m)/p); then b^p recovers the factorization of m.

theorem OMA.solution : OMA.R_Erdos672_erdos_672_R1_H2_R1.H2 := by
  intro m p hm h
  refine ⟨m.factorization.prod fun r e => r ^ (e / p), ?_⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  simp only [Finsupp.prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun r hr => ?_
  rw [← pow_mul, Nat.div_mul_cancel (h r (by simpa [Nat.support_factorization] using hr))]
