import OMAReductions.R_Erdos830_erdos_830_parts_i_R2

-- Step Erdos830.erdos_830.parts.i.R2.H3: a nonempty set of pairs in which every pair has another pair of larger sum is infinite.

namespace OMAHelp_e830

theorem inf_of_next {β : Type*} (S : Set β) (f : β → ℕ) (h0 : ∃ x, x ∈ S)
    (hs : ∀ x ∈ S, ∃ y ∈ S, f x < f y) : S.Infinite := by
  intro hfin
  obtain ⟨x, hx⟩ := h0
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image hfin.toFinset f ⟨x, hfin.mem_toFinset.2 hx⟩
  obtain ⟨y, hy, hlt⟩ := hs m (hfin.mem_toFinset.1 hm)
  exact absurd (hmax y (hfin.mem_toFinset.2 hy)) (not_le.2 hlt)

end OMAHelp_e830

open OMAHelp_e830 in
theorem OMA.solution : OMA.R_Erdos830_erdos_830_parts_i_R2.H3 := by
  intro h1 h2
  exact inf_of_next _ (fun p : ℕ × ℕ => p.1 + p.2) h1 h2
