import OMAStatements.S_mo_273830
import Mathlib

open Polynomial MeasureTheory

theorem OMA.mo273830_odd (b : ℝ) (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k + 1) * Real.exp (-b * x ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ => x ^ (2 * k + 1) * Real.exp (-b * x ^ 2)) volume
  have e : (fun x : ℝ => (-x) ^ (2 * k + 1) * Real.exp (-b * (-x) ^ 2)) =
      fun x => -(x ^ (2 * k + 1) * Real.exp (-b * x ^ 2)) := by
    funext x
    rw [Odd.neg_pow ⟨k, rfl⟩, neg_sq, neg_mul]
  simp only [e, integral_neg] at h
  linarith

theorem OMA.mo273830_even (b : ℝ) (hb : 0 < b) (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k) * Real.exp (-b * x ^ 2) =
      Real.sqrt (Real.pi / b) * ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) / (2 * b) ^ k := by
  have e1 : (fun x : ℝ => x ^ (2 * k) * Real.exp (-b * x ^ 2)) =
      fun x => (fun y : ℝ => y ^ (((2 * k : ℕ) : ℝ)) * Real.exp (-b * y ^ (2 : ℝ))) |x| := by
    funext x
    simp only
    rw [Real.rpow_natCast, Real.rpow_two, sq_abs, Even.pow_abs ⟨k, by ring⟩]
  rw [e1, integral_comp_abs (f := fun y : ℝ => y ^ (((2 * k : ℕ) : ℝ)) * Real.exp (-b * y ^ (2 : ℝ))),
    integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)) hb]
  have hg : Real.Gamma ((((2 * k : ℕ) : ℝ) + 1) / 2) = Real.Gamma (k + 1 / 2) := by
    congr 1
    push_cast
    ring
  rw [hg, Real.Gamma_nat_add_half]
  have hr : b ^ (-(((2 * k : ℕ) : ℝ) + 1) / 2) = (b ^ k)⁻¹ * (Real.sqrt b)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_neg hb.le, ← Real.rpow_neg hb.le,
      ← Real.rpow_add hb]
    congr 1
    push_cast
    ring
  rw [hr, Real.sqrt_div' _ hb.le]
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  field_simp
  ring

theorem OMA.mo273830_pair (g : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range (2 * n), g m = ∑ k ∈ Finset.range n, (g (2 * k) + g (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem OMA.mo273830_fact (k : ℕ) :
    ((2 * k).factorial : ℝ) = 2 ^ k * (k.factorial : ℝ) * ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) := by
  cases k with
  | zero => simp
  | succ j =>
    have h1 : 2 * (j + 1) = (2 * j + 1) + 1 := by ring
    have h2 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    have h3 := Nat.factorial_eq_mul_doubleFactorial (2 * j + 1)
    have h4 := Nat.doubleFactorial_two_mul (j + 1)
    rw [← h1] at h3
    rw [h2, h3, h4]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_mo_273830.main := by
  intro a ha f
  have hb : 0 < a / 2 := by positivity
  have hexp : ∀ x : ℝ, Real.exp (-(1 / 2) * a * x ^ 2) = Real.exp (-(a / 2) * x ^ 2) := fun x => by
    ring_nf
  simp_rw [hexp]
  have hint : ∀ m : ℕ, Integrable (fun x : ℝ => x ^ m * Real.exp (-(a / 2) * x ^ 2)) := by
    intro m
    have := integrable_rpow_mul_exp_neg_mul_sq hb (s := (m : ℝ))
      (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
    simpa [Real.rpow_natCast] using this
  have hL : ∫ x : ℝ, f.eval x * Real.exp (-(a / 2) * x ^ 2) =
      ∑ m ∈ Finset.range (f.natDegree + 1),
        f.coeff m * ∫ x : ℝ, x ^ m * Real.exp (-(a / 2) * x ^ 2) := by
    simp_rw [eval_eq_sum_range, Finset.sum_mul]
    rw [integral_finsetSum _ (fun m _ => ?_)]
    · apply Finset.sum_congr rfl
      intro m _
      rw [← integral_const_mul]
      congr 1
      funext x
      ring
    · simpa [mul_assoc] using (hint m).const_mul (f.coeff m)
  have hext : ∑ m ∈ Finset.range (f.natDegree + 1),
        f.coeff m * ∫ x : ℝ, x ^ m * Real.exp (-(a / 2) * x ^ 2) =
      ∑ m ∈ Finset.range (2 * (f.natDegree + 1)),
        f.coeff m * ∫ x : ℝ, x ^ m * Real.exp (-(a / 2) * x ^ 2) := by
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro m _ hm
    rw [Finset.mem_range, not_lt] at hm
    rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [hL, hext, OMA.mo273830_pair, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [OMA.mo273830_odd, mul_zero, add_zero, OMA.mo273830_even _ hb, ← coeff_zero_eq_eval_zero,
    coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul, OMA.mo273830_fact]
  have hs : Real.sqrt (Real.pi / (a / 2)) = Real.sqrt (2 * Real.pi / a) := by
    congr 1
    field_simp
  rw [hs, show 2 * (a / 2) = a by ring]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have e1 : a ^ k * a⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ ha.ne', one_pow]
  have e2 : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
  field_simp
  linear_combination (-(f.coeff (2 * k) * (1 / 2) ^ k * 2 ^ k)) * e1 - f.coeff (2 * k) * e2
