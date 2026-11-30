import OMAStatements.S_mo_51370
import Mathlib

theorem OMA.mo51370_gderiv (t : ℝ) :
    HasDerivAt (fun y : ℝ => (max 0 y) ^ 2) (2 * max 0 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h : (fun y : ℝ => (max 0 y) ^ 2) =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with y hy
      rw [max_eq_left (le_of_lt hy)]
      ring
    rw [max_eq_left ht.le, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h
  · have h0 : HasDerivAt (fun y : ℝ => y ^ 2) 0 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).congr_deriv (by norm_num)
    have h1 : HasDerivWithinAt (fun y : ℝ => (max 0 y) ^ 2) 0 (Set.Ici 0) 0 := by
      refine h0.hasDerivWithinAt.congr (fun y hy => ?_) (by simp)
      show (max 0 y) ^ 2 = y ^ 2
      rw [max_eq_right (Set.mem_Ici.mp hy)]
    have h2 : HasDerivWithinAt (fun y : ℝ => (max 0 y) ^ 2) 0 (Set.Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr (fun y hy => ?_) (by simp)
      show (max 0 y) ^ 2 = 0
      rw [max_eq_left (Set.mem_Iic.mp hy)]
      ring
    have h3 := h2.union h1
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h3
    simpa using h3
  · have h : (fun y : ℝ => (max 0 y) ^ 2) =ᶠ[nhds t] fun y => y ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with y hy
      rw [max_eq_right (le_of_lt hy)]
    have h0 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by norm_num)
    rw [max_eq_right ht.le]
    exact h0.congr_of_eventuallyEq h

theorem OMA.mo51370_gcd : ContDiff ℝ 1 (fun y : ℝ => (max 0 y) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (OMA.mo51370_gderiv t).differentiableAt, ?_⟩
  have h : deriv (fun y : ℝ => (max 0 y) ^ 2) = fun t => 2 * max 0 t :=
    funext fun t => (OMA.mo51370_gderiv t).deriv
  rw [h]
  exact continuous_const.mul (continuous_const.max continuous_id)

theorem OMA.solution : type_of% @OMA.S_mo_51370.main := by
  intro ρ hρ
  refine ⟨fun x => ((max 0 (1 + ρ - x)) ^ 2 - (max 0 (1 - ρ - x)) ^ 2) / (4 * ρ), ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ 1 (fun x : ℝ => (max 0 (1 + ρ - x)) ^ 2) :=
      OMA.mo51370_gcd.comp (contDiff_const.sub contDiff_id)
    have h2 : ContDiff ℝ 1 (fun x : ℝ => (max 0 (1 - ρ - x)) ^ 2) :=
      OMA.mo51370_gcd.comp (contDiff_const.sub contDiff_id)
    exact (h1.sub h2).div_const _
  · intro x hx
    rcases le_abs'.mp hx with h | h
    · show ((max 0 (1 + ρ - x)) ^ 2 - (max 0 (1 - ρ - x)) ^ 2) / (4 * ρ) = max 0 (1 - x)
      rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
      field_simp
      ring
    · show ((max 0 (1 + ρ - x)) ^ 2 - (max 0 (1 - ρ - x)) ^ 2) / (4 * ρ) = max 0 (1 - x)
      rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
      simp
  · intro x hx
    obtain ⟨h1, h2⟩ := abs_lt.mp hx
    show ((max 0 (1 + ρ - x)) ^ 2 - (max 0 (1 - ρ - x)) ^ 2) / (4 * ρ) = (1 - x + ρ) ^ 2 / (4 * ρ)
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
