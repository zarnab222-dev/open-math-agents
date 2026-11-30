import OMAStatements.S_mo_446963
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_446963.main := by
  intro m
  have hall : ∀ U : Submodule ℂ (Polynomial ℂ), (1 : Polynomial ℂ) ∈ U →
      (∀ q ∈ U, X * q ∈ U) → U = ⊤ := by
    intro U h1 hX
    have hpow : ∀ k : ℕ, (X : Polynomial ℂ) ^ k ∈ U := by
      intro k
      induction k with
      | zero => simpa using h1
      | succ k ih =>
        rw [pow_succ']
        exact hX _ ih
    rw [Submodule.eq_top_iff']
    intro q
    rw [q.as_sum_support_C_mul_X_pow]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    rw [← Polynomial.smul_eq_C_mul]
    exact U.smul_mem _ (hpow i)
  have hdown : ∀ U : Submodule ℂ (Polynomial ℂ), (∀ q ∈ U, -(derivative q) ∈ U) →
      ∀ k : ℕ, (X : Polynomial ℂ) ^ k ∈ U → (1 : Polynomial ℂ) ∈ U := by
    intro U hD k
    induction k with
    | zero =>
      intro h
      simpa using h
    | succ k ih =>
      intro h
      apply ih
      have h2 := hD _ h
      rw [Polynomial.derivative_X_pow] at h2
      have hk : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
      have h3 := U.smul_mem (-((k : ℂ) + 1)⁻¹) h2
      convert h3 using 1
      rw [Nat.add_sub_cancel, smul_neg, neg_smul, neg_neg, Polynomial.smul_eq_C_mul,
        ← mul_assoc, ← Polynomial.C_mul]
      rw [show ((k : ℂ) + 1)⁻¹ * (((k + 1 : ℕ)) : ℂ) = 1 by push_cast; field_simp]
      simp
  have e1 : OMA.S_mo_446963.cyclic 1 = ⊤ := by
    unfold OMA.S_mo_446963.cyclic
    exact sInf_eq_top.mpr (fun U hU => hall U hU.1 hU.2.1)
  have e2 : OMA.S_mo_446963.cyclic ((X : Polynomial ℂ) ^ m) = ⊤ := by
    unfold OMA.S_mo_446963.cyclic
    exact sInf_eq_top.mpr (fun U hU => hall U (hdown U hU.2.2 m hU.1) hU.2.1)
  rw [e1, e2]
