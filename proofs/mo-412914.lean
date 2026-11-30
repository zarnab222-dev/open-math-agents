import OMAStatements.S_mo_412914
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412914.main := by
  intro n hn x c
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h : ∀ k, (c - x k) - (∑ j, (c - x j)) / n = -(x k - (∑ j, x j) / n) := by
    intro k
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have e : (∑ k, (x k - (∑ j, x j) / n) * ((c - x k) - (∑ j, (c - x j)) / n)) / n =
      -((∑ k, (x k - (∑ j, x j) / n) ^ 2) / n) := by
    simp only [h, mul_neg, Finset.sum_neg_distrib, neg_div, sq]
  refine ⟨e, ?_⟩
  rw [e]
  exact neg_nonpos.mpr (div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) (Nat.cast_nonneg n))
