import OMAStatements.S_mo_181283
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181283.main := by
  intro a b c d x y hdet ⟨hT, hTx⟩
  unfold OMA.S_mo_181283.T at hT
  unfold OMA.S_mo_181283.Tx at hTx
  set P := a * Real.cos y + b * Real.sin y with hP
  set Q := c * Real.cos y + d * Real.sin y with hQ
  have hx := Real.sin_sq_add_cos_sq x
  have hy := Real.sin_sq_add_cos_sq y
  have hP0 : P = 0 := by
    have : P = Real.cos x * (P * Real.cos x + Q * Real.sin x) -
        Real.sin x * (-P * Real.sin x + Q * Real.cos x) := by linear_combination (-P) * hx
    rw [this, hT, hTx]; ring
  have hQ0 : Q = 0 := by
    have : Q = Real.sin x * (P * Real.cos x + Q * Real.sin x) +
        Real.cos x * (-P * Real.sin x + Q * Real.cos x) := by linear_combination (-Q) * hx
    rw [this, hT, hTx]; ring
  have hc : Real.cos y * (a * d - b * c) = 0 := by
    have : Real.cos y * (a * d - b * c) = d * P - b * Q := by rw [hP, hQ]; ring
    rw [this, hP0, hQ0]; ring
  have hs : Real.sin y * (a * d - b * c) = 0 := by
    have : Real.sin y * (a * d - b * c) = a * Q - c * P := by rw [hP, hQ]; ring
    rw [this, hP0, hQ0]; ring
  have hc0 : Real.cos y = 0 := (mul_eq_zero.1 hc).resolve_right hdet
  have hs0 : Real.sin y = 0 := (mul_eq_zero.1 hs).resolve_right hdet
  rw [hc0, hs0] at hy
  norm_num at hy
