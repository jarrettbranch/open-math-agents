import OMAReductions.R_Erdos386_erdos_386_variants_two_R1_H2_R1

-- Step Erdos386.erdos_386.variants.two.R1.H2.R1.H2: p = count Prime a, q = count Prime (b + 1); nth and count are inverse on primes.

theorem OMA.solution : OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R1.H2 := by
  intro a b
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  refine ⟨Nat.count Nat.Prime a, Nat.count Nat.Prime (b + 1), ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hax, hxb⟩, hx⟩
    refine ⟨Nat.count Nat.Prime x, ⟨Nat.count_monotone _ hax, ?_⟩, Nat.nth_count hx⟩
    have h1 : Nat.count Nat.Prime (x + 1) = Nat.count Nat.Prime x + 1 := by
      rw [Nat.count_succ, if_pos hx]
    have h2 := Nat.count_monotone Nat.Prime (show x + 1 ≤ b + 1 by omega)
    omega
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    have hp : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
    have hc := Nat.count_nth_of_infinite hinf i
    have hs : Nat.count Nat.Prime (Nat.nth Nat.Prime i + 1) = i + 1 := by
      rw [Nat.count_succ, if_pos hp, hc]
    refine ⟨⟨?_, ?_⟩, hp⟩
    · by_contra h
      have := Nat.count_monotone Nat.Prime (show Nat.nth Nat.Prime i + 1 ≤ a by omega)
      omega
    · by_contra h
      have := Nat.count_monotone Nat.Prime (show b + 1 ≤ Nat.nth Nat.Prime i by omega)
      omega
