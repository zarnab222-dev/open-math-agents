import OMAStatements.S_mo_362173
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_362173.main := by
  intro p a b c x y z
  unfold OMA.S_mo_362173.U
  constructor
  · intro h
    have h02 := congrFun (congrFun h 0) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h02
    first | linear_combination h02 | linear_combination -h02
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> first | ring1 | linear_combination h | linear_combination -h
