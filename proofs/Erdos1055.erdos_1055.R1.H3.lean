import OMAReductions.R_Erdos1055_erdos_1055_R1

-- Step Erdos1055.erdos_1055.R1.H3: for each r, a nonempty set of primes in which every element has a larger element is infinite.

namespace OMAHelp_e1055

theorem inf_of_next {β : Type*} (S : Set β) (f : β → ℕ) (h0 : ∃ x, x ∈ S)
    (hs : ∀ x ∈ S, ∃ y ∈ S, f x < f y) : S.Infinite := by
  intro hfin
  obtain ⟨x, hx⟩ := h0
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image hfin.toFinset f ⟨x, hfin.mem_toFinset.2 hx⟩
  obtain ⟨y, hy, hlt⟩ := hs m (hfin.mem_toFinset.1 hm)
  exact absurd (hmax y (hfin.mem_toFinset.2 hy)) (not_le.2 hlt)

end OMAHelp_e1055

open OMAHelp_e1055 in
theorem OMA.solution : OMA.R_Erdos1055_erdos_1055_R1.H3 := by
  intro h1 h2 r
  refine inf_of_next {p : ℕ | p.Prime ∧ Erdos1055.IsOfClass r p} id (h1 r) ?_
  intro p hp
  obtain ⟨q, a, b, c⟩ := h2 r p hp
  exact ⟨q, ⟨b, c⟩, a⟩
