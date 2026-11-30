import OMAStatements.S_mo_463464
import Mathlib

open MeasureTheory Filter Topology

theorem OMA.mh463464_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t / 4 - t ^ 3 / 2) * Real.exp (-t ^ 2))
      ((1 / 4 - 2 * x ^ 2 + x ^ 4) * Real.exp (-x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ => t / 4 - t ^ 3 / 2) (1 / 4 - 3 * x ^ 2 / 2) x := by
    have := ((hasDerivAt_id x).div_const 4).sub ((hasDerivAt_pow 3 x).div_const 2)
    convert this using 1 <;> first | rfl | (funext t; (try simp only [Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.add_apply, id]); ring) | (push_cast; ring) | norm_num | (norm_num; ring)
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2)) (Real.exp (-x ^ 2) * (-(2 * x))) x := by
    have h0 : HasDerivAt (fun t : ℝ => -t ^ 2) (-(2 * x)) x := by
      have := (hasDerivAt_pow 2 x).const_mul (-1 : ℝ)
      convert this using 1 <;> first | rfl | (funext t; (try simp only [Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.add_apply, id]); ring) | (push_cast; ring) | norm_num | (norm_num; ring)
    exact h0.exp
  convert h1.mul h2 using 1 <;> first | rfl | (funext t; (try simp only [Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.add_apply, id]); ring) | (push_cast; ring) | norm_num | (norm_num; ring)

theorem OMA.mh463464_int (n : ℕ) : Integrable (fun x : ℝ => x ^ n * Real.exp (-x ^ 2)) := by
  have := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (n : ℝ))
    (by have := n.cast_nonneg (α := ℝ); linarith)
  simpa [Real.rpow_natCast] using this

theorem OMA.mh463464_tend (n : ℕ) :
    Tendsto (fun x : ℝ => x ^ n * Real.exp (-x ^ 2)) (cocompact ℝ) (𝓝 0) := by
  have := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1) one_pos (n : ℝ)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine this.congr (fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, Real.abs_exp, Real.rpow_natCast]
  simp

theorem OMA.mh463464_core :
    ∫ x : ℝ, (1 - x ^ 2) ^ 2 * Real.exp (-x ^ 2) = 3 / 4 * Real.sqrt Real.pi := by
  have hint : Integrable (fun x : ℝ => (1 / 4 - 2 * x ^ 2 + x ^ 4) * Real.exp (-x ^ 2)) := by
    have := (((OMA.mh463464_int 0).const_mul (1 / 4)).sub
      ((OMA.mh463464_int 2).const_mul 2)).add (OMA.mh463464_int 4)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have htend : Tendsto (fun t : ℝ => (t / 4 - t ^ 3 / 2) * Real.exp (-t ^ 2))
      (cocompact ℝ) (𝓝 0) := by
    have := ((OMA.mh463464_tend 1).const_mul (1 / 4)).sub ((OMA.mh463464_tend 3).const_mul (1 / 2))
    simp only [mul_zero, sub_zero] at this
    refine this.congr (fun x => ?_)
    ring
  have hg : ∫ x : ℝ, (1 / 4 - 2 * x ^ 2 + x ^ 4) * Real.exp (-x ^ 2) = 0 - 0 :=
    integral_of_hasDerivAt_of_tendsto OMA.mh463464_deriv hint
      (htend.mono_left atBot_le_cocompact) (htend.mono_left atTop_le_cocompact)
  have hgauss : ∫ x : ℝ, Real.exp (-x ^ 2) = Real.sqrt Real.pi := by
    have := integral_gaussian 1
    simpa using this
  have he : Integrable (fun x : ℝ => Real.exp (-x ^ 2)) := by
    simpa using OMA.mh463464_int 0
  have hsplit : (fun x : ℝ => (1 - x ^ 2) ^ 2 * Real.exp (-x ^ 2)) =
      fun x => 3 / 4 * Real.exp (-x ^ 2) + (1 / 4 - 2 * x ^ 2 + x ^ 4) * Real.exp (-x ^ 2) := by
    funext x
    ring
  rw [hsplit, integral_add (he.const_mul _) hint, integral_const_mul, hgauss, hg]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_463464.main := by
  show ∫ t : ℝ, (OMA.S_mo_463464.normConst * OMA.S_mo_463464.mexicanHat t) ^ 2 = 1
  have hpi : (Real.pi ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt Real.pi := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, Real.sqrt_eq_rpow]
    norm_num
  have hpt : ∀ t : ℝ, (OMA.S_mo_463464.normConst * OMA.S_mo_463464.mexicanHat t) ^ 2 =
      4 / (3 * Real.sqrt Real.pi) * ((1 - t ^ 2) ^ 2 * Real.exp (-t ^ 2)) := by
    intro t
    unfold OMA.S_mo_463464.normConst OMA.S_mo_463464.mexicanHat
    have hexp : Real.exp (-t ^ 2 / 2) ^ 2 = Real.exp (-t ^ 2) := by
      rw [sq, ← Real.exp_add]
      ring_nf
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [mul_pow, mul_pow, div_pow, mul_pow, hexp, hpi, h3]
    norm_num
  simp_rw [hpt]
  rw [integral_const_mul, OMA.mh463464_core]
  have : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp
