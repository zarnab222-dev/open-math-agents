import OMAStatements.S_mo_415921
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_415921.main := by
  intro x p
  simp only [p, x]
  constructor <;> ring
