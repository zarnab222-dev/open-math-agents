import OMAStatements.S_mo_417353
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_417353.main := by
  refine ⟨?_, ?_⟩
  · intro x
    have h0 := Int.fract_nonneg x
    have h1 := Int.fract_lt_one x
    rw [abs_le]
    constructor <;> linarith
  · intro c hc
    have := hc 0 le_rfl zero_le_one
    norm_num at this
    linarith
