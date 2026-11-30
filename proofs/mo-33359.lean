import OMAStatements.S_mo_33359
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_33359.main := by
  intro n K h
  unfold OMA.S_mo_33359.alternatingInverse
  have := geom_sum_mul_neg (1 - K) n
  rw [h, sub_zero, sub_sub_cancel] at this
  exact this
