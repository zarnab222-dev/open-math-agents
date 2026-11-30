import OMAStatements.S_mo_352808
import Mathlib

open OMA.S_mo_352808

theorem OMA.mo352808_det (n : ℕ) (h : ℕ → ℕ) (h0 : h 0 = 1) :
    (cartan (n + 1) h).det = 1 := by
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
    fun k t => if k.val ≤ t.val then (h (t.val - k.val) : ℚ) else 0
  have hrow : (cartan (n + 1) h).det = U.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
    · intro j
      simp only [cartan, U, Fin.val_zero, Nat.sub_zero, Nat.zero_le, if_true]
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
    · intro i j
      simp only [cartan, U, Fin.val_succ, Fin.val_castSucc, one_mul]
      by_cases hij : i.val + 1 ≤ j.val
      · rw [if_pos hij]
        have e : j.val - i.val = (j.val - (i.val + 1)) + 1 := by omega
        rw [e, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      · rw [if_neg hij, zero_add]
        have e1 : j.val - (i.val + 1) = 0 := by omega
        have e2 : j.val - i.val = 0 := by omega
        rw [e1, e2]
  have htri : U.BlockTriangular id := by
    intro i j hij
    simp only [id] at hij
    simp only [U]
    rw [if_neg]
    exact not_le.mpr hij
  rw [hrow, Matrix.det_of_isUpperTriangular htri]
  simp [U, h0]

theorem OMA.solution : type_of% @OMA.S_mo_352808.main := by
  intro m hm h h0
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set C := cartan (n + 1) h with hC
  have hdet : IsUnit C.det := by rw [hC, OMA.mo352808_det n h h0]; exact isUnit_one
  let e : Fin (n + 1) → ℚ := Pi.single 0 1
  have hCe : Matrix.mulVec C e = fun _ => 1 := by
    funext k
    simp only [Matrix.mulVec, dotProduct, e, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [hC, cartan, Fin.val_zero, Nat.zero_sub, zero_add]
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton, h0, Nat.cast_one]
  have hinv : Matrix.mulVec C⁻¹ (fun _ => 1) = e := by
    rw [← hCe, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C hdet, Matrix.one_mulVec]
  have hsum : magnitude C = ∑ k, Matrix.mulVec C⁻¹ (fun _ => (1 : ℚ)) k := by
    unfold magnitude
    apply Finset.sum_congr rfl
    intro k _
    simp [Matrix.mulVec, dotProduct]
  rw [hsum, hinv]
  simp [e]
