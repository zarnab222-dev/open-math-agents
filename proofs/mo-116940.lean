import OMAStatements.S_mo_116940
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_116940.main := by
  intro p hp h0 hd
  apply hp
  rw [Polynomial.eq_C_of_derivative_eq_zero hd, Polynomial.coeff_zero_eq_eval_zero, h0, map_zero]
