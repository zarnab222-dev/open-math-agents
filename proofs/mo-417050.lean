import OMAStatements.S_mo_417050
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_417050.main := by
  intro d n v j k l hjk hjl hkl
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_diff, Set.mem_univ, true_and,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  constructor
  · rintro h m ⟨h1, h2, h3⟩
    exact h m ⟨h2, h3⟩ h1
  · rintro h m ⟨h2, h3⟩ h1
    exact h m ⟨h1, h2, h3⟩
