import OMAStatements.S_mo_306800
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_306800.main := by
  intro n hn r B
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hset : {x : EuclideanSpace ℝ (Fin n) | ‖x‖ < r ∧ ‖x‖ < B} =
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (min r B) := by
    ext x
    simp [lt_min_iff]
  rw [hset, EuclideanSpace.volume_ball, Fintype.card_fin]
