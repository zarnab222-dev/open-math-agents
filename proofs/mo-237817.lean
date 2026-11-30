import OMAStatements.S_mo_237817
import Mathlib

open OMA.S_mo_237817

theorem OMA.mo237817_pow {R : Type} [CommRing R] (n k : ℕ) :
    (shift R n) ^ k = Matrix.of fun i j : Fin n => if j.val = i.val + k then (1 : R) else 0 := by
  induction k with
  | zero =>
    ext i j
    simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ k ih =>
    ext i j
    rw [pow_succ, ih, Matrix.mul_apply]
    simp only [shift, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    by_cases hik : i.val + k < n
    · rw [Finset.sum_eq_single ⟨i.val + k, hik⟩]
      · simp only [if_true]
        by_cases hj : j.val = i.val + k + 1
        · rw [if_pos hj, if_pos (by omega)]
        · rw [if_neg hj, if_neg (by omega)]
      · intro r _ hr
        have : r.val ≠ i.val + k := fun h => hr (Fin.ext h)
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · rw [if_neg (by omega)]
      · intro r _
        have : r.val ≠ i.val + k := by omega
        simp [this]

theorem OMA.mo237817_nil {R : Type} [CommRing R] (n k : ℕ) (hk : n ≤ k) :
    (shift R n) ^ k = 0 := by
  rw [OMA.mo237817_pow]
  ext i j
  simp only [Matrix.of_apply, Matrix.zero_apply]
  rw [if_neg (by omega)]

theorem OMA.mo237817_neg {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (f : Module.End R M) (j : ℕ) (Y : M) : ((-f) ^ j) Y = ((-1 : R) ^ j) • (f ^ j) Y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ' f, Module.End.mul_apply,
      LinearMap.neg_apply, map_smul, pow_succ, mul_neg_one, neg_smul]

theorem OMA.mo237817_expand {R : Type} [CommRing R] (n k : ℕ) (e X : Matrix (Fin n) (Fin n) R) :
    (ad e)^[k] X = ∑ m ∈ Finset.range (k + 1),
      ((k.choose m : R) * (-1) ^ (k - m)) • (e ^ m * (X * e ^ (k - m))) := by
  have hc0 : Commute (LinearMap.mulLeft R e) (LinearMap.mulRight R e) := by
    ext X : 1
    simp [Module.End.mul_apply, mul_assoc]
  have hc : Commute (LinearMap.mulLeft R e) (-(LinearMap.mulRight R e)) := hc0.neg_right
  have hf : ad e = ⇑(LinearMap.mulLeft R e + -(LinearMap.mulRight R e)) := by
    funext Y
    simp [ad, sub_eq_add_neg]
  rw [hf, ← Module.End.coe_pow, hc.add_pow, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro m _
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.natCast_apply, OMA.mo237817_neg,
    LinearMap.pow_mulLeft, LinearMap.pow_mulRight, ← Nat.cast_smul_eq_nsmul R]
  simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul]
  congr 1
  ring

theorem OMA.mo237817_entry (n a b : ℕ) (hn : 2 ≤ n) :
    ((shift ℚ n) ^ a * (Matrix.single (⟨n - 1, by omega⟩ : Fin n) (⟨0, by omega⟩ : Fin n) (1 : ℚ) *
      (shift ℚ n) ^ b)) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = if a = n - 1 ∧ b = n - 1 then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · rw [Matrix.single_mul_apply_same, OMA.mo237817_pow, OMA.mo237817_pow]
    simp only [Matrix.of_apply]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · intro r _ hr
    rw [Matrix.single_mul_apply_of_ne (1 : ℚ) _ _ _ _ hr, mul_zero]
  · simp

theorem OMA.solution : type_of% @OMA.S_mo_237817.main := by
  refine ⟨fun n hn => ⟨?_, ?_⟩, ?_⟩
  · intro X _
    rw [OMA.mo237817_expand]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    by_cases h : n ≤ m
    · rw [OMA.mo237817_nil n m h]; simp
    · rw [OMA.mo237817_nil n (2 * n - 1 - m) (by omega)]; simp
  · refine ⟨Matrix.single ⟨n - 1, by omega⟩ ⟨0, by omega⟩ 1, ?_, ?_⟩
    · apply Matrix.trace_single_eq_of_ne
      intro h
      rw [Fin.ext_iff] at h
      simp at h
      omega
    · intro h
      have h2 := congrFun (congrFun h ⟨0, by omega⟩) ⟨n - 1, by omega⟩
      rw [OMA.mo237817_expand] at h2
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h2
      simp only [OMA.mo237817_entry n _ _ hn] at h2
      rw [Finset.sum_eq_single (n - 1)] at h2
      · rw [if_pos ⟨rfl, by omega⟩, mul_one] at h2
        have hc : ((2 * n - 2).choose (n - 1) : ℚ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (by omega)).ne'
        exact mul_ne_zero hc (pow_ne_zero _ (by norm_num)) h2
      · intro m _ hm
        rw [if_neg (fun h => hm h.1), mul_zero]
      · intro hm
        exact absurd (Finset.mem_range.mpr (by omega)) hm
  · intro n p hn hp hnp X _
    rw [OMA.mo237817_expand]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    by_cases h0 : m = 0
    · subst h0
      rw [Nat.sub_zero, OMA.mo237817_nil n p hnp]; simp
    by_cases hmp : m = p
    · subst hmp
      rw [OMA.mo237817_nil n m hnp]; simp
    have hz : ((p.choose m : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_self h0 (by omega))
    rw [hz, zero_mul, zero_smul]
