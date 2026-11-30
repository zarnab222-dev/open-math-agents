import OMAStatements.S_mo_227954
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_227954.main := by
  intro n k g weight hw
  have hmin : ∀ t, ∃ v : Fin (k+1), ∀ w, g t v ≤ g t w := by
    intro t
    obtain ⟨v, -, hv⟩ := Finset.exists_min_image Finset.univ (g t) Finset.univ_nonempty
    exact ⟨v, fun w => hv w (Finset.mem_univ w)⟩
  choose u hu using hmin
  refine ⟨u, hu, fun v => ?_⟩
  exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hu t (v t)) (hw t)
