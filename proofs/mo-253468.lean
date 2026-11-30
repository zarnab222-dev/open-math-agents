import OMAStatements.S_mo_253468
import Mathlib

namespace OMA.B253468

open OMA.S_mo_253468

theorem sub (a y : ℝ) : |a| ^ 3 + 3 * (a * |a|) * (y - a) ≤ |y| ^ 3 := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg ha, abs_of_nonneg hy]
    nlinarith [mul_nonneg (sq_nonneg (y - a)) (by linarith : (0:ℝ) ≤ y + 2 * a)]
  · rw [abs_of_nonneg ha, abs_of_nonpos hy]
    nlinarith [mul_nonneg (mul_nonneg ha ha) (neg_nonneg.mpr hy), pow_nonneg ha 3,
      pow_nonneg (neg_nonneg.mpr hy) 3]
  · rw [abs_of_nonpos ha, abs_of_nonneg hy]
    nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.mpr ha) (neg_nonneg.mpr ha)) hy,
      pow_nonneg (neg_nonneg.mpr ha) 3, pow_nonneg hy 3]
  · rw [abs_of_nonpos ha, abs_of_nonpos hy]
    nlinarith [mul_nonneg (sq_nonneg (y - a)) (by linarith : (0:ℝ) ≤ -y - 2 * a)]

theorem cvx : ConvexOn ℝ Set.univ (fun y : ℝ => |y| ^ 3) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ s t hs ht hst
  set z := s * x + t * y
  have h1 := sub z x
  have h2 := sub z y
  have key : s * (x - z) + t * (y - z) = 0 := by
    simp only [z]
    have : t = 1 - s := by linarith
    subst this
    ring
  simp only [smul_eq_mul]
  have e : s * (|z| ^ 3 + 3 * (z * |z|) * (x - z)) + t * (|z| ^ 3 + 3 * (z * |z|) * (y - z))
      = |z| ^ 3 := by
    have : s * (|z| ^ 3 + 3 * (z * |z|) * (x - z)) + t * (|z| ^ 3 + 3 * (z * |z|) * (y - z))
        = (s + t) * |z| ^ 3 + 3 * (z * |z|) * (s * (x - z) + t * (y - z)) := by ring
    rw [this, key, hst]; ring
  nlinarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h2 ht]

end OMA.B253468

open OMA.S_mo_253468 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253468.main) := by
  intro h
  have hx := h (fun y : ℝ => |y| ^ 3)
    (fun n : ℕ => (2 * (n:ℝ) + 3) / (3 * ((n:ℝ) + 1) ^ 2))
    (fun n : ℕ => (-1 : ℝ) ^ n * ((n:ℝ) + 1)) 0 OMA.B253468.cvx
    (by intro y; simp)
    (by intro y hy; simpa using hy)
    (by intro n; positivity)
    (by
      refine antitone_nat_of_succ_le (fun n => ?_)
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hn : (0:ℝ) ≤ n := n.cast_nonneg
      nlinarith [sq_nonneg (n:ℝ), mul_nonneg hn (sq_nonneg (n:ℝ))])
    (by
      have hh := (Real.tendsto_sum_range_one_div_nat_succ_atTop).const_mul_atTop
        (by norm_num : (0:ℝ) < 2 / 3)
      refine Filter.tendsto_atTop_mono (fun N => ?_) hh
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun n _ => ?_)
      have hn : (0:ℝ) ≤ n := n.cast_nonneg
      rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith)
    (by
      have hs : Summable (fun n : ℕ => 1 / ((n:ℝ) + 1) ^ 2) := by
        have := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
        exact (summable_nat_add_iff 1).mpr this |>.congr (fun n => by push_cast; ring)
      refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) hs
      have hn : (0:ℝ) ≤ n := n.cast_nonneg
      have h1 : (2 * (n:ℝ) + 3) / (3 * ((n:ℝ) + 1) ^ 2) ≤ 1 / ((n:ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h0 : 0 ≤ (2 * (n:ℝ) + 3) / (3 * ((n:ℝ) + 1) ^ 2) := by positivity
      calc ((2 * (n:ℝ) + 3) / (3 * ((n:ℝ) + 1) ^ 2)) ^ 2 ≤ (1 / ((n:ℝ) + 1)) ^ 2 :=
            pow_le_pow_left₀ h0 h1 2
        _ = 1 / ((n:ℝ) + 1) ^ 2 := by rw [div_pow, one_pow])
    (by
      intro n
      refine ⟨3 * (((-1 : ℝ) ^ n * ((n:ℝ) + 1)) * |(-1 : ℝ) ^ n * ((n:ℝ) + 1)|), ?_, ?_⟩
      · intro y
        exact OMA.B253468.sub _ y
      · have hn : (0:ℝ) < n + 1 := by positivity
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hn]
        push_cast
        field_simp
        ring)
  have hb : ∀ n : ℕ, 1 ≤ |(-1 : ℝ) ^ n * ((n:ℝ) + 1)| := by
    intro n
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hn : (0:ℝ) ≤ n := n.cast_nonneg
    rw [abs_of_nonneg (by linarith)]
    linarith
  have := (hx.abs).eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by simp))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp this
  have := hN N le_rfl
  have := hb N
  simp at *
  linarith
