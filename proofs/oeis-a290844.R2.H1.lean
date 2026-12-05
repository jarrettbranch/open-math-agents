import OMAReductions.R_oeis_a290844_R2

-- Step oeis-a290844.R2.H1: write N = p q; the sum splits into q complete residue blocks, each equal to the sum of x^k over ZMod p, which is -1 or 0 by FiniteField.sum_pow_units.

namespace OMA.H_a290844
open Finset
theorem sumZ (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) :
    ∑ x : ZMod p, x ^ k = if p - 1 ∣ k then -1 else 0 := by
  classical
  have hu := FiniteField.sum_pow_units (ZMod p) k
  rw [ZMod.card] at hu
  rw [← hu]
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x ↦ x, Units.val_injective⟩
  have hm : univ.map φ = univ \ {0} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, φ] using! isUnit_iff_ne_zero
  calc ∑ x : ZMod p, x ^ k = ∑ x ∈ univ \ {(0 : ZMod p)}, x ^ k := by
        rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton,
          zero_pow (by omega), add_zero]
    _ = ∑ x : (ZMod p)ˣ, (x ^ k : ZMod p) := by simp [φ, ← hm, univ.sum_map φ]
theorem sumR (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∑ j ∈ range p, ((j : ℕ) : ZMod p) ^ k = ∑ x : ZMod p, x ^ k := by
  refine Finset.sum_nbij' (fun j : ℕ => (j : ZMod p)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro a _; exact mem_univ _
  · intro a _; exact mem_range.2 (ZMod.val_lt a)
  · intro a ha; exact ZMod.val_natCast_of_lt (mem_range.1 ha)
  · intro a _; exact ZMod.natCast_zmod_val a
  · intro a _; rfl
theorem block (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) (q : ℕ) :
    ∑ i ∈ Icc 1 (p * q), ((i : ℕ) : ZMod p) ^ k = (q : ZMod p) * ∑ x : ZMod p, x ^ k := by
  have hp := (Fact.out : p.Prime).pos
  induction q with
  | zero => simp
  | succ q ih =>
    have e1 : Icc 1 (p * (q + 1)) = Ioc 0 (p * (q + 1)) := rfl
    have e2 : Icc 1 (p * q) = Ioc 0 (p * q) := rfl
    rw [e2] at ih
    rw [e1, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le (p * q)) (by nlinarith), ih,
      ← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range,
      show p * (q + 1) + 1 - (p * q + 1) = p by rw [Nat.add_sub_add_right, mul_add, mul_one, Nat.add_sub_cancel_left]]
    have h3 : ∑ j ∈ range p, ((p * q + 1 + j : ℕ) : ZMod p) ^ k =
        ∑ j ∈ range p, (((j + 1 : ℕ)) : ZMod p) ^ k := by
      refine sum_congr rfl fun j _ => ?_
      congr 1
      push_cast
      rw [ZMod.natCast_self]
      ring
    rw [h3, ← sumR p k]
    have h4 : ∑ j ∈ range p, ((j + 1 : ℕ) : ZMod p) ^ k = ∑ j ∈ range p, ((j : ℕ) : ZMod p) ^ k := by
      have a1 := Finset.sum_range_succ (fun j => ((j : ℕ) : ZMod p) ^ k) p
      have a2 := Finset.sum_range_succ' (fun j => ((j : ℕ) : ZMod p) ^ k) p
      rw [ZMod.natCast_self, zero_pow (by omega)] at a1
      simp only [Nat.cast_zero, zero_pow (show k ≠ 0 by omega), add_zero] at a1 a2
      rw [← a2, a1]
    rw [h4]
    push_cast
    ring
end OMA.H_a290844

theorem OMA.solution : OMA.R_oeis_a290844_R2.H1 := by
  intro p N k hp hpN hk
  have := Fact.mk hp
  obtain ⟨q, rfl⟩ := hpN
  rw [Nat.mul_div_cancel_left q hp.pos]
  push_cast
  rw [OMA.H_a290844.block p k hk q, OMA.H_a290844.sumZ p k hk]
  split_ifs <;> ring
