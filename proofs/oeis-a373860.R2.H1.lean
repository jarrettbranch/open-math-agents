import OMAReductions.R_oeis_a373860_R2

-- Step oeis-a373860.R2.H1: the first 128 terms are given as an explicit list; each step is certified as the least admissible value (kernel check), so terms k agrees with the list, and a n = n is read off for the listed n.

namespace OMA.H_a373860
open OMA.S_oeis_a373860
def cond (l : List ℕ) (m : ℕ) : Bool := decide (0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (partner l))
def good (l : List ℕ) (m : ℕ) : Bool := cond l m && (List.range m).all (fun j => !cond l j)
def L : List ℕ := [67, 136, 134, 128, 124, 154, 61, 140, 143, 133, 121, 122, 132, 119, 130, 177, 125, 59, 126, 115, 118, 120, 159, 117, 116, 114, 112, 110, 53, 108, 106, 104, 105, 91, 102, 99, 141, 129, 47, 98, 94, 100, 43, 92, 86, 96, 95, 123, 85, 88, 41, 90, 77, 82, 84, 81, 80, 78, 75, 111, 93, 37, 76, 74, 68, 70, 31, 64, 62, 72, 65, 87, 55, 66, 29, 60, 63, 69, 49, 58, 56, 52, 54, 23, 50, 46, 44, 48, 45, 57, 51, 19, 42, 17, 38, 34, 32, 40, 39, 35, 13, 36, 25, 26, 30, 33, 27, 11, 24, 22, 28, 21, 16, 18, 7, 20, 15, 5, 14, 10, 12, 9, 8, 6, 4, 3, 2, 1]
theorem next_eq (l : List ℕ) (m : ℕ) (h : good l m = true) : next l = m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    cond, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨h1, h2⟩ := h
  apply le_antisymm (Nat.sInf_le h1)
  apply le_csInf ⟨m, h1⟩
  intro j hj
  by_contra hlt
  exact h2 j (by omega) hj
theorem hgood : ∀ k < 124, good (L.drop (124 - k)) (L.getD (123 - k) 0) = true := by
  decide +kernel
theorem hdrop : ∀ i < 124, L.drop i = L.getD i 0 :: L.drop (i + 1) := by
  decide +kernel
theorem hterms : ∀ k ≤ 124, terms k = L.drop (124 - k) := by
  intro k hk
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [show terms (k + 1) = next (terms k) :: terms k from rfl, ih (by omega),
      next_eq _ _ (hgood k (by omega)), hdrop (124 - (k + 1)) (by omega),
      show 124 - (k + 1) + 1 = 124 - k by omega, show 124 - (k + 1) = 123 - k by omega]
end OMA.H_a373860

open OMA.S_oeis_a373860 in
theorem OMA.solution : OMA.R_oeis_a373860_R2.H1 := by
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · unfold a
    rw [OMA.H_a373860.hterms _ (by norm_num)]
    decide +kernel
