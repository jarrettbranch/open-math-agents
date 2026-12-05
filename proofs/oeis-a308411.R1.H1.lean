import OMAReductions.R_oeis_a308411_R1

-- Step oeis-a308411.R1.H1: explicit witnesses (i, j, k) with k <= 57 for each n <= 225; the first 57 primes are certified against Nat.nth by kernel evaluation of the prime counting function, and the alternating sums are kernel-evaluated.

namespace OMA.H_a308411
def PT : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269]
def ST : List ℤ := [0, 2, 1, 4, 3, 8, 5, 12, 7, 16, 13, 18, 19, 22, 21, 26, 27, 32, 29, 38, 33, 40, 39, 44, 45, 52, 49, 54, 53, 56, 57, 70, 61, 76, 63, 86, 65, 92, 71, 96, 77, 102, 79, 112, 81, 116, 83, 128, 95, 132, 97, 136, 103, 138, 113, 144, 119, 150]
def WT : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (0, 0, 0), (0, 0, 2), (0, 0, 1), (1, 0, 1), (0, 1, 1), (2, 0, 1), (1, 1, 2), (1, 1, 1), (3, 0, 2), (3, 0, 1), (0, 2, 1), (3, 0, 3), (2, 1, 2), (2, 1, 1), (2, 1, 4), (2, 1, 3), (4, 0, 2), (4, 0, 1), (1, 2, 2), (1, 2, 1), (1, 2, 4), (1, 2, 3), (1, 2, 6), (4, 0, 5), (3, 1, 2), (3, 1, 1), (3, 1, 4), (0, 3, 2), (0, 3, 1), (0, 3, 4), (0, 3, 3), (3, 1, 5), (5, 0, 2), (5, 0, 1), (5, 0, 4), (5, 0, 3), (2, 2, 2), (2, 2, 1), (2, 2, 4), (2, 2, 3), (2, 2, 6), (3, 1, 11), (2, 2, 8), (2, 2, 5), (5, 0, 10), (0, 3, 12), (1, 2, 18), (2, 2, 7), (4, 1, 2), (4, 1, 1), (4, 1, 4), (4, 1, 3), (4, 1, 6), (2, 2, 11), (1, 3, 2), (1, 3, 1), (1, 3, 4), (1, 3, 3), (1, 3, 6), (4, 1, 7), (1, 3, 8), (1, 3, 5), (2, 2, 16), (4, 1, 9), (6, 0, 2), (6, 0, 1), (6, 0, 4), (6, 0, 3), (6, 0, 6), (1, 3, 9), (6, 0, 8), (6, 0, 5), (3, 2, 2), (3, 2, 1), (3, 2, 4), (3, 2, 3), (3, 2, 6), (3, 1, 27), (3, 2, 8), (3, 2, 5), (1, 3, 16), (0, 4, 2), (0, 4, 1), (0, 4, 4), (0, 4, 3), (0, 4, 6), (1, 3, 20), (0, 4, 8), (0, 4, 5), (3, 2, 11), (3, 2, 12), (1, 3, 19), (0, 4, 7), (0, 4, 10), (5, 0, 34), (6, 0, 17), (5, 1, 2), (5, 1, 1), (5, 1, 4), (5, 1, 3), (5, 1, 6), (0, 4, 14), (5, 1, 8), (5, 1, 5), (3, 2, 20), (1, 3, 25), (0, 4, 15), (5, 1, 7), (2, 3, 2), (2, 3, 1), (2, 3, 4), (2, 3, 3), (2, 3, 6), (5, 1, 11), (2, 3, 8), (2, 3, 5), (5, 1, 14), (5, 1, 13), (0, 4, 19), (2, 3, 7), (2, 3, 10), (5, 1, 15), (5, 1, 16), (2, 3, 9), (5, 1, 18), (2, 3, 11), (2, 3, 12), (5, 1, 17), (7, 0, 2), (7, 0, 1), (7, 0, 4), (7, 0, 3), (7, 0, 6), (2, 3, 15), (7, 0, 8), (7, 0, 5), (2, 3, 18), (0, 4, 30), (0, 3, 43), (7, 0, 7), (7, 0, 10), (3, 2, 31), (3, 2, 38), (7, 0, 9), (4, 2, 2), (4, 2, 1), (4, 2, 4), (4, 2, 3), (4, 2, 6), (7, 0, 13), (4, 2, 8), (4, 2, 5), (2, 3, 24), (7, 0, 15), (7, 0, 16), (4, 2, 7), (4, 2, 10), (3, 2, 35), (5, 1, 34), (4, 2, 9), (7, 0, 20), (4, 2, 11), (1, 4, 2), (1, 4, 1), (1, 4, 4), (1, 4, 3), (1, 4, 6), (7, 0, 21), (1, 4, 8), (1, 4, 5), (4, 2, 16), (7, 0, 23), (4, 2, 18), (1, 4, 7), (1, 4, 10), (4, 2, 17), (4, 2, 20), (1, 4, 9), (2, 3, 38), (1, 4, 11), (1, 4, 12), (4, 2, 19), (1, 4, 14), (1, 4, 13), (7, 0, 30), (1, 3, 49), (2, 3, 42), (1, 4, 15), (1, 4, 16), (1, 3, 51), (1, 4, 18), (5, 1, 39), (6, 1, 2), (6, 1, 1), (6, 1, 4), (6, 1, 3), (6, 1, 6), (4, 2, 27), (6, 1, 8), (6, 1, 5), (1, 4, 22), (1, 4, 21), (2, 3, 48), (6, 1, 7), (6, 1, 10), (1, 4, 23), (1, 4, 24), (6, 1, 9), (4, 2, 36), (6, 1, 11), (6, 1, 12), (5, 1, 45), (6, 1, 14), (6, 1, 13), (1, 4, 28), (1, 4, 27), (3, 3, 2), (3, 3, 1), (3, 3, 4), (3, 3, 3), (3, 3, 6), (3, 2, 57), (3, 3, 8), (3, 3, 5), (6, 1, 20)]
theorem hST : ∀ k < 58, (∑ m ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k - m) * ((PT.getD (m - 1) 0 : ℕ) : ℤ)) = ST.getD k 0 := by
  decide +kernel
theorem hW : ∀ n < 226, 1 < n → 0 < (WT.getD n (0, 0, 0)).2.2 ∧ (WT.getD n (0, 0, 0)).2.2 < 58 ∧
    (n : ℤ) = 2 ^ (WT.getD n (0, 0, 0)).1 * 3 ^ (WT.getD n (0, 0, 0)).2.1 + ST.getD (WT.getD n (0, 0, 0)).2.2 0 := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem hpr : ∀ m < 57, Nat.nth Nat.Prime m = PT.getD m 0 := by
  intro m hm
  interval_cases m
  · have h : Nat.count Nat.Prime 2 = 0 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 3 = 1 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 5 = 2 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 7 = 3 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 11 = 4 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 13 = 5 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 17 = 6 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 19 = 7 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 23 = 8 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 29 = 9 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 31 = 10 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 37 = 11 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 41 = 12 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 43 = 13 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 47 = 14 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 53 = 15 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 59 = 16 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 61 = 17 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 67 = 18 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 71 = 19 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 73 = 20 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 79 = 21 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 83 = 22 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 89 = 23 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 97 = 24 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 101 = 25 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 103 = 26 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 107 = 27 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 109 = 28 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 113 = 29 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 127 = 30 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 131 = 31 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 137 = 32 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 139 = 33 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 149 = 34 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 151 = 35 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 157 = 36 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 163 = 37 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 167 = 38 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 173 = 39 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 179 = 40 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 181 = 41 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 191 = 42 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 193 = 43 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 197 = 44 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 199 = 45 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 211 = 46 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 223 = 47 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 227 = 48 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 229 = 49 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 233 = 50 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 239 = 51 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 241 = 52 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 251 = 53 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 257 = 54 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 263 = 55 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
  · have h : Nat.count Nat.Prime 269 = 56 := by decide +kernel
    conv_lhs => rw [← h]
    rw [Nat.nth_count (by norm_num)]; decide +kernel
end OMA.H_a308411

open OMA.S_oeis_a308411 in
theorem OMA.solution : OMA.R_oeis_a308411_R1.H1 := by
  intro n h1 h2
  obtain ⟨hk0, hk, he⟩ := OMA.H_a308411.hW n (by omega) h1
  refine ⟨(OMA.H_a308411.WT.getD n (0, 0, 0)).1, (OMA.H_a308411.WT.getD n (0, 0, 0)).2.1,
    (OMA.H_a308411.WT.getD n (0, 0, 0)).2.2, hk0, ?_⟩
  rw [he, ← OMA.H_a308411.hST _ hk]
  congr 1
  unfold s
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  unfold pr
  rw [OMA.H_a308411.hpr (m - 1) (by omega)]
