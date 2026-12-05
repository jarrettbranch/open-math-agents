import OMAReductions.R_Erdos917_erdos_917_parts_ii_R2

-- Step Erdos917.erdos_917.parts.ii.R2.H3: two-sided epsilon bounds around n^2/4 give asymptotic equivalence (little-o of the difference).

namespace OMAHelp_e917

open Filter Asymptotics

theorem equiv_of_bounds (u w : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (hw : ∀ᶠ n in atTop, 0 < w n)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, u n ≤ (c + ε) * w n)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (c - ε) * w n ≤ u n) :
    u ~[atTop] (fun n => c * w n) := by
  rw [IsEquivalent, isLittleO_iff]
  intro δ hδ
  filter_upwards [hw, hu (δ * c) (by positivity), hl (δ * c) (by positivity)] with n h0 h1 h2
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_pos (by positivity : 0 < c * w n), abs_le]
  constructor <;> nlinarith

end OMAHelp_e917

open OMAHelp_e917 Filter Asymptotics in
theorem OMA.solution : OMA.R_Erdos917_erdos_917_parts_ii_R2.H3 := by
  intro h1 h2
  have key := equiv_of_bounds (fun n : ℕ => (Erdos917.f 6 n : ℝ)) (fun n : ℕ => (n : ℝ) ^ 2) (1 / 4)
    (by norm_num) (by filter_upwards [eventually_ge_atTop 1] with n hn; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                      positivity) h1 h2
  convert key using 1
  funext n; ring
