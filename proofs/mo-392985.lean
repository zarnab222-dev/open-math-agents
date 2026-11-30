import OMAStatements.S_mo_392985
import Mathlib

theorem OMA.carry392985 (a d M : ℕ) (hM : 0 < M) : (a + d) % M < a % M ↔ M ≤ a % M + d % M := by
  have hx := Nat.mod_lt a hM
  have hy := Nat.mod_lt d hM
  rw [Nat.add_mod]
  by_cases h : a % M + d % M < M
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (not_lt.1 h), Nat.mod_eq_of_lt (by omega)]; omega

theorem OMA.solution : type_of% @OMA.S_mo_392985.main := by
  intro q n B hq hB
  haveI := Fact.mk hq
  unfold OMA.S_mo_392985.totalDescents OMA.S_mo_392985.totalValuations
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have hmono : OMA.S_mo_392985.primeAt i ≤ OMA.S_mo_392985.primeAt (i + 1) := by
    unfold OMA.S_mo_392985.primeAt
    exact (Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self i)).le
  rw [padicValNat_choose (by omega) (hB i hi'), Finset.card_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  have key := OMA.carry392985 (OMA.S_mo_392985.primeAt i - 1)
    (OMA.S_mo_392985.primeAt (i + 1) - 1 - (OMA.S_mo_392985.primeAt i - 1)) (q ^ m) (pow_pos hq.pos m)
  rw [show OMA.S_mo_392985.primeAt i - 1 + (OMA.S_mo_392985.primeAt (i + 1) - 1 -
    (OMA.S_mo_392985.primeAt i - 1)) = OMA.S_mo_392985.primeAt (i + 1) - 1 by omega] at key
  exact if_congr key rfl rfl
