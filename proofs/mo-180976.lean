import OMAStatements.S_mo_180976
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_180976.main := by
  refine ⟨?_, ?_⟩
  · intro a b c
    rw [Matrix.det_fin_two_of]
    ring
  · unfold OMA.S_mo_180976.value
    decide +kernel
