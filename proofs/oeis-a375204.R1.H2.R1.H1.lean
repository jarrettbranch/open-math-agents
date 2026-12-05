import OMAReductions.R_oeis_a375204_R1_H2_R1

-- Step oeis-a375204.R1.H2.R1.H1: every representable n below 43 already has a representation with first coordinate at most 2 (finite kernel check), so the least one is below 3; unrepresentable n give -1.

namespace OMA.H_a375204_lt3
theorem tab : ∀ a < 7, ∀ b < 7, ∀ c < 7, a * a + b * b + c * c < 43 →
    ∃ x < 3, ∃ y < 7, ∃ z < 7, a * a + b * b + c * c = x * x + y * y + z * z := by
  decide +kernel
end OMA.H_a375204_lt3

theorem OMA.solution : OMA.R_oeis_a375204_R1_H2_R1.H1 := by
  classical
  intro n hn
  unfold OMA.S_oeis_a375204.a
  split_ifs with h
  · obtain ⟨y, z, hyz⟩ := Nat.find_spec h
    set x := Nat.find h with hx
    have e : n = x * x + y.natAbs * y.natAbs + z.natAbs * z.natAbs := by
      have h1 : ((y.natAbs * y.natAbs : ℕ) : ℤ) = y ^ 2 := by
        push_cast; rw [abs_mul_abs_self]; ring
      have h2 : ((z.natAbs * z.natAbs : ℕ) : ℤ) = z ^ 2 := by
        push_cast; rw [abs_mul_abs_self]; ring
      have : (n : ℤ) = ((x * x + y.natAbs * y.natAbs + z.natAbs * z.natAbs : ℕ) : ℤ) := by
        push_cast at h1 h2 ⊢; rw [h1, h2, hyz]; ring
      exact_mod_cast this
    have bx : x < 7 := by nlinarith
    have byy : y.natAbs < 7 := by nlinarith
    have bz : z.natAbs < 7 := by nlinarith
    obtain ⟨x', hx', y', -, z', -, e'⟩ :=
      OMA.H_a375204_lt3.tab x bx _ byy _ bz (by omega)
    have hm : Nat.find h ≤ x' := Nat.find_min' h ⟨y', z', by
      have : n = x' * x' + y' * y' + z' * z' := by omega
      rw [this]; push_cast; ring⟩
    have : (Nat.find h : ℤ) < 3 := by exact_mod_cast (show Nat.find h < 3 by omega)
    exact this
  · norm_num
