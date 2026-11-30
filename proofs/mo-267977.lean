import OMAStatements.S_mo_267977
import Mathlib

namespace OMA.B267977

open OMA.S_mo_267977

theorem prime_sub (H : Type*) [Monoid H] (P : Set H) (hP : PrimeIdeal H P) :
    P ⊆ OMA.S_mo_267977.nonunits H := by
  intro x hx hu
  apply hP.1
  ext y
  simp only [Set.mem_univ, iff_true]
  have := hP.2.1 x hx (↑(hu.unit⁻¹) * y)
  rwa [← mul_assoc, IsUnit.mul_val_inv, one_mul] at this

theorem prime_eq (H : Type*) [Monoid H] (k : ℕ) (hk : 0 < k) (P : Set H)
    (hP : PrimeIdeal H P) (hsub : nonunitsPower H k ⊆ P) : P = OMA.S_mo_267977.nonunits H := by
  apply Set.Subset.antisymm (prime_sub H P hP)
  intro x hx
  have hpow : x ^ k ∈ P := by
    apply hsub
    refine ⟨fun _ => x, fun _ => hx, ?_⟩
    simp [List.ofFn_const, List.prod_replicate]
  clear hsub hk
  induction k with
  | zero =>
    have h1 : (1 : H) ∈ P := by simpa using hpow
    exact absurd isUnit_one (prime_sub H P hP h1)
  | succ m ih =>
    rw [pow_succ] at hpow
    rcases hP.2.2 _ _ hpow with h | h
    · exact ih h
    · exact h

end OMA.B267977

theorem OMA.solution : type_of% @OMA.S_mo_267977.main := by
  intro H _ k hk
  apply csSup_le'
  intro n hn
  obtain ⟨P, hP0, hP⟩ := hn
  by_contra hlt
  push_neg at hlt
  have h0 := hP ⟨0, by omega⟩
  have h1 := hP ⟨1, by omega⟩
  have e1 : (Fin.succ (⟨0, by omega⟩ : Fin n)) = Fin.castSucc (⟨1, by omega⟩ : Fin n) := Fin.ext rfl
  have e0 : (Fin.castSucc (⟨0, by omega⟩ : Fin n)) = 0 := Fin.ext rfl
  rw [e0, hP0] at h0
  rw [e1] at h0
  have hA := OMA.B267977.prime_eq H k hk _ h0.1 h0.2.1
  have hB := OMA.B267977.prime_eq H k hk _ h1.1 (h0.2.1.trans h1.2.1)
  have := h1.2
  rw [hA, hB] at this
  exact this.ne rfl
