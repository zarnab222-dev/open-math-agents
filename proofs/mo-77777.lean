import OMAStatements.S_mo_77777
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_77777.main := by
  intro a n x ha
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [pow_one, sub_sub_cancel]
    rw [pow_succ, pow_mul]
