import OMAStatements.S_mo_457497
import Mathlib

theorem OMA.h457497_aux : ∀ s ∈ (Finset.univ : Finset (Fin 2 → Bool)).powerset,
    (∀ u ∈ s, ∀ v ∈ s, u ≠ v → 2 ≤ 8 * (Finset.univ.filter fun i => u i ≠ v i).card ∧
      2 * (Finset.univ.filter fun i => u i ≠ v i).card ≤ 2) → s.card ≤ 2 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_457497.main := by
  unfold OMA.S_mo_457497.valid OMA.S_mo_457497.distance
  refine ⟨fun s hs => OMA.h457497_aux s (Finset.mem_powerset.2 (Finset.subset_univ s)) hs, ?_⟩
  refine ⟨{fun _ => false, fun i => decide (i = 0)}, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
