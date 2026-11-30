import OMAStatements.S_mo_63593
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_63593.main := by
  intro a b
  have h : ∫ t in (0:ℝ)..1, (a*t+b)^2 = a^2/3 + a*b + b^2 := by
    have e : (fun t : ℝ => (a*t+b)^2) = fun t => a^2 * t^2 + (2*a*b) * t + b^2 := by
      funext t; ring
    rw [e, intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    · simp [integral_pow]
      ring
    all_goals first
      | exact (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
      | exact (continuous_const.mul continuous_id).intervalIntegrable _ _
      | exact continuous_const.intervalIntegrable _ _
      | exact ((continuous_const.mul (continuous_pow 2)).add
          (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [h]
  nlinarith [sq_nonneg a]
