import OMAStatements.S_mo_34968
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_34968.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ x y h
    have h1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    have h2 : ‖x‖ + ‖y‖ ≤ 2 := by
      nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg x, norm_nonneg y]
    linarith
  · refine ⟨1, -1, ?_, ?_⟩
    · norm_num
    · norm_num
