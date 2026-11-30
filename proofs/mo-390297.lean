import OMAStatements.S_mo_390297
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390297.main) := by
  intro h
  apply h
  refine ⟨2, 5, 3, 6, 4, 7, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
