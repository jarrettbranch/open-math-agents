import OMAReductions.R_Erdos1003_erdos_1003_R2

-- Step Erdos1003.erdos_1003.R2.H3: a nonempty set of naturals in which every element has a larger element is infinite.

namespace OMAHelp_e1003

theorem inf_of_next {β : Type*} (S : Set β) (f : β → ℕ) (h0 : ∃ x, x ∈ S)
    (hs : ∀ x ∈ S, ∃ y ∈ S, f x < f y) : S.Infinite := by
  intro hfin
  obtain ⟨x, hx⟩ := h0
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image hfin.toFinset f ⟨x, hfin.mem_toFinset.2 hx⟩
  obtain ⟨y, hy, hlt⟩ := hs m (hfin.mem_toFinset.1 hm)
  exact absurd (hmax y (hfin.mem_toFinset.2 hy)) (not_le.2 hlt)

end OMAHelp_e1003

open OMAHelp_e1003 Nat in
theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R2.H3 := by
  intro h1 h2
  refine inf_of_next {n : ℕ | φ n = φ (n + 1)} id h1 ?_
  intro n hn
  obtain ⟨m, a, b⟩ := h2 n hn
  exact ⟨m, b, a⟩
