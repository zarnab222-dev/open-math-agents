import OMAStatements.S_mo_369125
import Mathlib

open OMA.S_mo_369125 Filter

theorem OMA.mo369125_pow (m : ℕ) (x : Fin m → ℝ) (a : ℝ) (n : ℕ) :
    expectedF m x a n = ((∑ i, (1 - a * x i ^ 2) ^ 2) / m) ^ n := by
  unfold expectedF
  rw [div_pow]
  congr 1
  rw [← Fin.prod_const, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.prod_pow]

theorem OMA.solution : type_of% @OMA.S_mo_369125.main := by
  intro m x hx a ha
  obtain ⟨i0, hi0⟩ := hx
  have hm : (0 : ℝ) < m := by
    have : 0 < m := Fin.pos i0
    exact_mod_cast this
  set r := (∑ i, (1 - a * x i ^ 2) ^ 2) / (m : ℝ) with hr
  have hfun : expectedF m x a = fun n => r ^ n := by
    funext n
    exact OMA.mo369125_pow m x a n
  have hr0 : 0 ≤ r := by
    apply div_nonneg _ hm.le
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hS4 : 0 < ∑ i, x i ^ 4 := by
    have h1 : x i0 ^ 4 ≤ ∑ i, x i ^ 4 :=
      Finset.single_le_sum (f := fun i => x i ^ 4) (fun i _ => by positivity) (Finset.mem_univ i0)
    have h2 : 0 < x i0 ^ 4 := by positivity
    linarith
  have hrexp : r = 1 - 2 * a * moment m x 2 + a ^ 2 * moment m x 4 := by
    rw [hr]
    unfold moment
    have e : ∑ i, (1 - a * x i ^ 2) ^ 2 =
        (m : ℝ) - 2 * a * ∑ i, x i ^ 2 + a ^ 2 * ∑ i, x i ^ 4 := by
      have : ∀ i, (1 - a * x i ^ 2) ^ 2 = 1 - 2 * a * x i ^ 2 + a ^ 2 * x i ^ 4 := fun i => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    rw [e]
    field_simp
  have hM4 : 0 < moment m x 4 := by
    unfold moment
    positivity
  have hiff : r ≤ 1 ↔ a ≤ 2 * moment m x 2 / moment m x 4 := by
    rw [le_div_iff₀ hM4, hrexp]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  rw [hfun, ← hiff]
  constructor
  · rintro ⟨L, hL⟩
    by_contra h
    push_neg at h
    exact not_tendsto_nhds_of_tendsto_atTop (tendsto_pow_atTop_atTop_of_one_lt h) L hL
  · intro h
    rcases h.lt_or_eq with h | h
    · exact ⟨0, tendsto_pow_atTop_nhds_zero_of_lt_one hr0 h⟩
    · refine ⟨1, ?_⟩
      simp only [h, one_pow]
      exact tendsto_const_nhds
