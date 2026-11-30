import OMAStatements.S_mo_454369
import Mathlib

theorem OMA.mo454369_t4 (n : ℤ) :
    (((-1 : ℝ) ^ n * Real.exp (-Real.pi) ^ ((n : ℝ) ^ 2) : ℝ) : ℂ) =
      jacobiTheta₂_term n (1 / 2) Complex.I := by
  rw [← Real.exp_mul, jacobiTheta₂_term]
  push_cast
  have h : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (1 / 2) + (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * Complex.I
      = (n : ℂ) * ((Real.pi : ℂ) * Complex.I) + (-(Real.pi : ℂ) * (n : ℂ) ^ 2) := by
    linear_combination ((Real.pi : ℂ) * (n : ℂ) ^ 2) * Complex.I_sq
  rw [h, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]

theorem OMA.mo454369_t2 (n : ℤ) :
    ((Real.exp (-Real.pi) ^ (((n : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) =
      Complex.exp (-((Real.pi : ℂ) / 4)) * jacobiTheta₂_term n (Complex.I / 2) Complex.I := by
  rw [← Real.exp_mul, jacobiTheta₂_term, ← Complex.exp_add]
  push_cast
  congr 1
  linear_combination (-((Real.pi : ℂ) * (n : ℂ) + (Real.pi : ℂ) * (n : ℂ) ^ 2)) * Complex.I_sq

theorem OMA.solution : type_of% @OMA.S_mo_454369.main := by
  show OMA.S_mo_454369.theta4 (Real.exp (-Real.pi * Real.sqrt 1)) /
    OMA.S_mo_454369.theta2 (Real.exp (-Real.pi * Real.sqrt 1)) - 1 = 0
  rw [Real.sqrt_one, mul_one]
  have h4 : ((OMA.S_mo_454369.theta4 (Real.exp (-Real.pi)) : ℝ) : ℂ) =
      jacobiTheta₂ (1 / 2) Complex.I := by
    rw [OMA.S_mo_454369.theta4, Complex.ofReal_tsum]
    simp only [OMA.mo454369_t4]
    rfl
  have h2 : ((OMA.S_mo_454369.theta2 (Real.exp (-Real.pi)) : ℝ) : ℂ) =
      Complex.exp (-((Real.pi : ℂ) / 4)) * jacobiTheta₂ (Complex.I / 2) Complex.I := by
    rw [OMA.S_mo_454369.theta2, Complex.ofReal_tsum]
    simp only [OMA.mo454369_t2]
    rw [tsum_mul_left]
    rfl
  have hfe : jacobiTheta₂ (1 / 2) Complex.I =
      Complex.exp (-((Real.pi : ℂ) / 4)) * jacobiTheta₂ (Complex.I / 2) Complex.I := by
    rw [jacobiTheta₂_functional_equation]
    have e0 : (-Complex.I * Complex.I) = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    have e1 : -(Real.pi : ℂ) * Complex.I * (1 / 2) ^ 2 / Complex.I = -((Real.pi : ℂ) / 4) := by
      rw [div_eq_mul_inv, Complex.inv_I]
      linear_combination ((Real.pi : ℂ) / 4) * Complex.I_sq
    have e2 : (1 / 2 : ℂ) / Complex.I = -(Complex.I / 2) := by
      rw [div_eq_mul_inv, Complex.inv_I]; ring
    have e3 : (-1 : ℂ) / Complex.I = Complex.I := by
      rw [div_eq_mul_inv, Complex.inv_I]; ring
    rw [e0, e1, e2, e3, jacobiTheta₂_neg_left, Complex.one_cpow, div_one, one_mul]
  have heq : OMA.S_mo_454369.theta4 (Real.exp (-Real.pi)) =
      OMA.S_mo_454369.theta2 (Real.exp (-Real.pi)) := by
    exact_mod_cast (h4.trans (hfe.trans h2.symm))
  have hsum : Summable (fun n : ℤ => Real.exp (-Real.pi) ^ (((n : ℝ) + 1 / 2) ^ 2)) := by
    rw [← Complex.summable_ofReal]
    simp only [OMA.mo454369_t2]
    exact ((summable_jacobiTheta₂_term_iff _ _).mpr (by simp)).mul_left _
  have hpos : 0 < OMA.S_mo_454369.theta2 (Real.exp (-Real.pi)) :=
    hsum.tsum_pos (fun n => (Real.rpow_pos_of_pos (Real.exp_pos _) _).le) 0
      (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  rw [heq, div_self hpos.ne', sub_self]
