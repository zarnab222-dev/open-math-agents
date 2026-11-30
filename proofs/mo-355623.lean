import OMAStatements.S_mo_355623
import Mathlib

open OMA.S_mo_355623

theorem OMA.solution : type_of% @OMA.S_mo_355623.main := by
  intro f p k hp hf
  have hnum : detNum f p k = (f : ℂ) ^ 2 * detDen f p := by
    simp only [detNum, detDen, Matrix.det_fin_two_of]
    push_cast
    ring
  have hden : detDen f p = (f : ℂ) * (Complex.I * ((Real.sqrt p : ℝ) : ℂ)) := by
    simp only [detDen, Matrix.det_fin_two_of, omega]
    rw [Complex.ext_iff]
    simp
    ring
  have hsq : 0 < Real.sqrt p := Real.sqrt_pos.2 hp
  have hden0 : ‖detDen f p‖ ≠ 0 := by
    rw [hden, norm_ne_zero_iff]
    apply mul_ne_zero
    · exact_mod_cast hf
    · apply mul_ne_zero Complex.I_ne_zero
      exact_mod_cast hsq.ne'
  rw [hnum, norm_mul, mul_div_assoc, div_self hden0, mul_one, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  field_simp
