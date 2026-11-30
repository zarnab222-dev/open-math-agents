import OMAStatements.S_mo_287223
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_287223.main := by
  intro D r tau u0
  refine ⟨fun n => (OMA.S_mo_287223.step D r tau)^[n] u0, rfl, fun n => ?_⟩
  simp only
  rw [Function.iterate_succ_apply']
