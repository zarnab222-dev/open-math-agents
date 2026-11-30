import OMAStatements.S_mo_455194
import Mathlib

open OMA.S_mo_455194

theorem OMA.solution : type_of% @OMA.S_mo_455194.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold field
    fun_prop
  · simp [field]
  · simp [sol₁, sol₂]
  · simp [sol₁, sol₂]
  · intro t ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [sol₁, field] using hasDerivAt_id' t
    · have h : |t - t| = 0 := by simp
      simpa [sol₁, field, h] using hasDerivAt_id' t
    · simpa [sol₂, field] using hasDerivAt_id' t
    · have h1 : Real.sqrt |t + t ^ 2 / 4 - t| = t / 2 := by
        have : t + t ^ 2 / 4 - t = (t / 2) ^ 2 := by ring
        rw [this, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by linarith)]
      have hd : HasDerivAt (fun s : ℝ => s + s ^ 2 / 4) (1 + (2 * t) / 4) t := by
        apply HasDerivAt.add (hasDerivAt_id' t)
        simpa using (hasDerivAt_pow 2 t).div_const 4
      simp only [sol₂, field, h1]
      convert hd using 1
      ring
