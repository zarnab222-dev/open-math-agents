import OMAStatements.S_mo_168798
import Mathlib

open Polynomial

theorem OMA.vdm168798_eval {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) (hx : Function.Injective x)
    (i k : Fin n) : (OMA.S_mo_168798.L x i).eval (x k) = if k = i then 1 else 0 := by
  unfold OMA.S_mo_168798.L
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  split_ifs with hki
  · subst hki
    apply inv_mul_cancel₀
    rw [Finset.prod_ne_zero_iff]
    intro m hm
    exact sub_ne_zero.2 (hx.ne (Finset.ne_of_mem_erase hm).symm)
  · rw [Finset.prod_eq_zero (f := fun m => x k - x m) (Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩) (sub_self _), mul_zero]

theorem OMA.vdm168798_deg {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) (i : Fin n) :
    (OMA.S_mo_168798.L x i).natDegree < n := by
  unfold OMA.S_mo_168798.L
  refine lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_
  rw [natDegree_prod_of_monic _ _ (fun m _ => monic_X_sub_C (x m))]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have := i.2
  omega

theorem OMA.solution : type_of% @OMA.S_mo_168798.main := by
  intro K _ n x hx
  have h1 : OMA.S_mo_168798.V x * OMA.S_mo_168798.Minv x = 1 := by
    ext k i
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [OMA.S_mo_168798.V, OMA.S_mo_168798.Minv]
    have he := eval_eq_sum_range' (OMA.vdm168798_deg x i) (x k)
    rw [OMA.vdm168798_eval x hx i k] at he
    rw [he, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  exact ⟨h1, mul_eq_one_comm.1 h1⟩
