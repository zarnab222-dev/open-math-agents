import OMAStatements.S_mo_408565
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_408565.main := by
  have hV : ∀ r, OMA.S_mo_408565.V r = max (min r 1) 0 := by
    intro r
    unfold OMA.S_mo_408565.V
    have e : {x : ℝ | x ∈ Set.Ioo 0 1 ∧ x < r} = Set.Ioo 0 (min 1 r) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_Ioo, lt_min_iff]
      tauto
    rw [e, Real.volume_Ioo, ENNReal.toReal_ofReal', sub_zero, min_comm]
  refine ⟨hV, fun hd => ?_⟩
  apply not_differentiableAt_abs_zero
  have h2 : DifferentiableAt ℝ (fun r => 2 * OMA.S_mo_408565.V r - r) 0 :=
    (hd.const_mul 2).sub differentiableAt_id
  apply h2.congr_of_eventuallyEq
  have hI : Set.Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hI] with r hr
  rw [hV r]
  rcases le_total r 0 with h | h
  · rw [abs_of_nonpos h, min_eq_left (by linarith [hr.2]), max_eq_right h]
    ring
  · rw [abs_of_nonneg h, min_eq_left (by linarith [hr.2]), max_eq_left h]
    ring
