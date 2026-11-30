import OMAStatements.S_mo_295205
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_295205.main := by
  intro n A B C D u v hu hv hA hB
  refine ⟨Matrix.replicateCol Unit u * Matrix.replicateRow Unit v, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    simp only [Pi.zero_apply] at hi hj
    have := congrFun (congrFun h i) j
    simp [Matrix.mul_apply, hi, hj] at this
  · calc _ ≤ (Matrix.replicateCol Unit u).rank := Matrix.rank_mul_le_left _ _
      _ ≤ 1 := by simpa using Matrix.rank_le_card_width (Matrix.replicateCol Unit u)
  · have e1 : A * (Matrix.replicateCol Unit u * Matrix.replicateRow Unit v) * B =
        Matrix.replicateCol Unit (A *ᵥ u) * Matrix.replicateRow Unit (v ᵥ* B) := by
      rw [Matrix.replicateCol_mulVec, Matrix.replicateRow_vecMul]
      simp only [Matrix.mul_assoc]
    have e2 : C * (Matrix.replicateCol Unit u * Matrix.replicateRow Unit v) * D =
        Matrix.replicateCol Unit (C *ᵥ u) * Matrix.replicateRow Unit (v ᵥ* D) := by
      rw [Matrix.replicateCol_mulVec, Matrix.replicateRow_vecMul]
      simp only [Matrix.mul_assoc]
    rw [e1, e2, hA, hB, sub_self]
