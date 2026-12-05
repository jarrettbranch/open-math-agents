import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_even_R2

-- Step Erdos349.erdos_349.variants.floor_3_halves_even.R2.H3: a nonempty set of naturals in which every element has a larger element is infinite.

namespace OMAHelp_e349

theorem inf_of_next {β : Type*} (S : Set β) (f : β → ℕ) (h0 : ∃ x, x ∈ S)
    (hs : ∀ x ∈ S, ∃ y ∈ S, f x < f y) : S.Infinite := by
  intro hfin
  obtain ⟨x, hx⟩ := h0
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image hfin.toFinset f ⟨x, hfin.mem_toFinset.2 hx⟩
  obtain ⟨y, hy, hlt⟩ := hs m (hfin.mem_toFinset.1 hm)
  exact absurd (hmax y (hfin.mem_toFinset.2 hy)) (not_le.2 hlt)

end OMAHelp_e349

open OMAHelp_e349 in
theorem OMA.solution : OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R2.H3 := by
  intro h1 h2
  exact inf_of_next _ id h1 h2
