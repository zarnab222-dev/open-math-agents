import OMAStatements.S_mo_350709
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_350709.main := by
  intro a b c s hab hcs
  simp only
  have e1 : a * s ^ 2 + b * c ^ 2 - a = (b - a) * c ^ 2 := by linear_combination a * hcs
  have e2 : b - (a * s ^ 2 + b * c ^ 2) = (b - a) * s ^ 2 := by linear_combination (-b) * hcs
  have p1 := mul_nonneg (sub_nonneg.2 hab) (sq_nonneg c)
  have p2 := mul_nonneg (sub_nonneg.2 hab) (sq_nonneg s)
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
