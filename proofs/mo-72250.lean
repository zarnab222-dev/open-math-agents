import OMAStatements.S_mo_72250
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_72250.main := by
  intro m n r s v w
  let U : Matrix (Fin m) (Fin 2) ℝ :=
    Matrix.of fun i k => if k = 0 then (if i = r then 1 else 0) else (if i = s then 1 else 0)
  let W : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun k j => if k = 0 then v j else w j
  calc _ = (U * W).rank := by
          congr 1
          ext i j
          simp only [U, W, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
          simp
    _ ≤ U.rank := Matrix.rank_mul_le_left _ _
    _ ≤ 2 := by simpa using Matrix.rank_le_card_width U
