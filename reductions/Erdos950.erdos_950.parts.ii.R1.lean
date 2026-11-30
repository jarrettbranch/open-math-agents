import FormalConjectures.ErdosProblems.«950»
import Mathlib

/-! A finite prime constellation in the upper half of an interval retains its
reciprocal mass under translation. A disjoint interval can therefore supply a
fixed increment each time the constellation reappears sufficiently far out. -/
namespace OMA.R_Erdos950_erdos_950_parts_ii_R1

open Filter Erdos950

def H1 : Prop := ∀ m B : ℕ, ∃ t ≥ B, ∀ p ∈ Finset.Ioo (m/2) m,
  Nat.Prime p → Nat.Prime (t+p)

def H2 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N,
  c ≤ ∑ p ∈ (Finset.Ioo (n/2) (n-m)).filter Nat.Prime, (1 : ℝ) / (n-p : ℝ)

theorem main : H1 → H2 → type_of% @Erdos950.erdos_950.parts.ii := by
  classical
  intro shifts bulk
  obtain ⟨c, hc, intervals⟩ := bulk
  let near (n : ℕ) := (Finset.Ioo (n/2) n).filter Nat.Prime
  let w (n p : ℕ) := (1 : ℝ) / (n-p : ℝ)
  have pos {n p : ℕ} (h : p < n) : 0 ≤ w n p := by
    dsimp [w]
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast h.le))
  have peaks (k B : ℕ) : ∃ n ≥ B, (k : ℝ)*c ≤ ∑ p ∈ near n, w n p := by
    induction k generalizing B with
    | zero =>
      refine ⟨B, le_rfl, ?_⟩
      simp only [Nat.cast_zero, zero_mul]
      exact Finset.sum_nonneg fun p hp => pos (Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1).2
    | succ k ih =>
      obtain ⟨m, _, hm⟩ := ih 0
      obtain ⟨N, hN⟩ := intervals m
      obtain ⟨t, ht, hprime⟩ := shifts m (max B (max N (m+1)))
      let n := t+m
      let old := (near m).image (fun p => t+p)
      let more := (Finset.Ioo (n/2) (n-m)).filter Nat.Prime
      have hmore : c ≤ ∑ p ∈ more, w n p := hN n (by dsimp [n]; omega)
      have hold : ∑ p ∈ old, w n p = ∑ p ∈ near m, w m p := by
        dsimp [old]
        rw [Finset.sum_image (by intro a ha b hb eq; exact Nat.add_left_cancel eq)]
        apply Finset.sum_congr rfl
        intro p hp
        dsimp [w,n]
        push_cast
        ring
      have disj : Disjoint old more := by
        rw [Finset.disjoint_left]
        intro x hx hy
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
        have lo := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hy).1).2
        dsimp [n] at lo
        omega
      have sub : old ∪ more ⊆ near n := by
        intro x hx
        rcases Finset.mem_union.mp hx with ho | hf
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ho
          obtain ⟨hi, hpr⟩ := Finset.mem_filter.mp hp
          have pl := (Finset.mem_Ioo.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr (by dsimp [n]; constructor <;> omega),
            hprime p hi hpr⟩
        · obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hf
          obtain ⟨lo,up⟩ := Finset.mem_Ioo.mp hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨lo, by omega⟩,hp⟩
      have mono := Finset.sum_le_sum_of_subset_of_nonneg (f := w n) sub
        (fun p hp _ => pos (Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1).2)
      rw [Finset.sum_union disj, hold] at mono
      refine ⟨n, by dsimp [n]; omega, ?_⟩
      push_cast
      linarith
  apply (EReal.eq_top_iff_forall_lt _).mpr
  intro y
  obtain ⟨k, hk⟩ := exists_nat_gt (y/c)
  have hy : y < (k : ℝ)*c := (div_lt_iff₀ hc).mp hk
  apply lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hy)
  apply le_limsup_of_frequently_le'
  apply frequently_atTop.2
  intro B
  obtain ⟨n, hB, hn⟩ := peaks k B
  refine ⟨n,hB,EReal.coe_le_coe_iff.mpr (hn.trans ?_)⟩
  unfold f
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hi,hpr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ioo.mp hi).2,Nat.prime_iff.mp hpr⟩
  · intro p hp _
    exact pos (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)

end OMA.R_Erdos950_erdos_950_parts_ii_R1