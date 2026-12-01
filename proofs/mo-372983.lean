import OMAStatements.S_mo_372983
import Mathlib

/-!
The statement as formalized fails at the instance w = [(1, false), (0, false), (1, false)].
The file instantiates the statement there and the kernel evaluates the closed proposition.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372983.main) := by
  intro h
  have h' := h ([(1, false), (0, false), (1, false)])
  revert h'
  decide +kernel
