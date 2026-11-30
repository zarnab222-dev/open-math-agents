import OMAStatements.S_mo_416182
import Mathlib

theorem OMA.mo416182_detR (u : Matrix (Fin 2) (Fin 2) ℤ) :
    (OMA.S_mo_416182.toReal u).det = (u.det : ℝ) := by
  simp [OMA.S_mo_416182.toReal, Matrix.det_fin_two]

theorem OMA.solution : type_of% @OMA.S_mo_416182.main := by
  intro N hN
  refine ⟨fun a b ha hb => ⟨?_, ?_⟩, fun b hb => ?_⟩
  · rintro ⟨u, hdet, hdvd, hbu⟩
    exact ⟨1, u, one_ne_zero, Or.inl hdet, hdvd, by rw [one_smul]; exact hbu⟩
  · rintro ⟨t, u, ht, hdet, hdvd, hbu⟩
    have h1 : b.det = t ^ 2 * (u.det : ℝ) * a.det := by
      rw [hbu, Matrix.det_smul, Matrix.det_mul, OMA.mo416182_detR, Fintype.card_fin]
      ring
    rw [ha, hb] at h1
    rcases hdet with hd | hd
    · rw [hd] at h1
      push_cast at h1
      have h2 : (t - 1) * (t + 1) = 0 := by linear_combination -h1
      rcases mul_eq_zero.mp h2 with h3 | h3
      · have : t = 1 := by linarith
        subst this
        exact ⟨u, hd, hdvd, by rw [hbu, one_smul]⟩
      · have : t = -1 := by linarith
        subst this
        refine ⟨-u, ?_, ?_, ?_⟩
        · rw [Matrix.det_neg, hd]
          simp
        · rw [Matrix.neg_apply]
          exact (dvd_neg).mpr hdvd
        · rw [hbu]
          ext i j
          simp only [OMA.S_mo_416182.toReal, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.map_apply, Matrix.neg_apply, smul_eq_mul, Int.cast_neg, eq_intCast]
          ring
    · rw [hd] at h1
      push_cast at h1
      nlinarith [sq_nonneg t]
  · rcases lt_or_gt_of_ne hb with hneg | hpos
    · have hs : 0 < Real.sqrt (-b.det) := Real.sqrt_pos.mpr (by linarith)
      have hs2 : Real.sqrt (-b.det) ^ 2 = -b.det := Real.sq_sqrt (by linarith)
      have hu : OMA.S_mo_416182.toReal !![1, 0; 0, -1] * OMA.S_mo_416182.toReal !![1, 0; 0, -1] = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [OMA.S_mo_416182.toReal, Matrix.mul_apply, Fin.sum_univ_two]
      have hudet : (OMA.S_mo_416182.toReal !![1, 0; 0, -1]).det = -1 := by
        rw [OMA.mo416182_detR]
        simp [Matrix.det_fin_two_of]
      refine ⟨(1 / Real.sqrt (-b.det)) • (OMA.S_mo_416182.toReal !![1, 0; 0, -1] * b), ?_,
        Real.sqrt (-b.det), !![1, 0; 0, -1], hs.ne', Or.inr (by simp [Matrix.det_fin_two_of]),
        by simp, ?_⟩
      · rw [Matrix.det_smul, Matrix.det_mul, hudet, Fintype.card_fin, div_pow, hs2]
        have hd0 : b.det ≠ 0 := hb
        field_simp
      · rw [Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, hu, Matrix.one_mul,
          mul_one_div_cancel hs.ne', one_smul]
    · have hs : 0 < Real.sqrt b.det := Real.sqrt_pos.mpr hpos
      have hs2 : Real.sqrt b.det ^ 2 = b.det := Real.sq_sqrt hpos.le
      have hu1 : OMA.S_mo_416182.toReal 1 = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_416182.toReal]
      refine ⟨(1 / Real.sqrt b.det) • b, ?_, Real.sqrt b.det, 1, hs.ne', Or.inl (by simp),
        by simp, ?_⟩
      · rw [Matrix.det_smul, Fintype.card_fin, div_pow, hs2]
        field_simp
      · rw [hu1, Matrix.one_mul, smul_smul, mul_one_div_cancel hs.ne', one_smul]
