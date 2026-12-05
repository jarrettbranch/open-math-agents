import OMAReductions.R_Erdos912_erdos_912_variants_tao_R2

-- Step Erdos912.erdos_912.variants.tao.R2.H3: two-sided epsilon bounds around sqrt(2 pi) (n / log n)^(1/2) give asymptotic equivalence (little-o of the difference).

namespace OMAHelp_e912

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

end OMAHelp_e912

open OMAHelp_e912 Filter Asymptotics in
theorem OMA.solution : OMA.R_Erdos912_erdos_912_variants_tao_R2.H3 := by
  intro h1 h2
  refine equiv_of_bounds (fun n : ℕ => (Erdos912.h n : ℝ)) (fun n : ℕ => ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ))
    (Real.sqrt (2 * Real.pi)) (by positivity) ?_ h1 h2
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos hn'
  exact Real.rpow_pos_of_pos (div_pos (by linarith) hl) _
