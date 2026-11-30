import OMAStatements.S_mo_179742
import Mathlib

theorem OMA.sq179742 (m : ℕ) : (2 * m + 1) ^ 2 = 8 * OMA.S_mo_179742.tri m + 1 := by
  unfold OMA.S_mo_179742.tri
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
  rw [ht, ← two_mul, Nat.mul_div_cancel_left _ two_pos]
  nlinarith [ht]

theorem OMA.sumsq179742 (k : ℕ) (f : Fin k → ℕ) :
    ∑ i, (2 * f i + 1) ^ 2 = 8 * ∑ i, OMA.S_mo_179742.tri (f i) + k := by
  simp only [OMA.sq179742, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

def OMA.equiv179742 (n k : ℕ) : OMA.S_mo_179742.TriRep n k ≃ OMA.S_mo_179742.OddRep n k := by
  unfold OMA.S_mo_179742.TriRep OMA.S_mo_179742.OddRep
  exact
  { toFun := fun f => ⟨fun i => 2 * f.1 i + 1, fun i => ⟨f.1 i, rfl⟩, by
      rw [OMA.sumsq179742, f.2]⟩
    invFun := fun g => ⟨fun i => g.1 i / 2, by
      have hg : ∀ i, 2 * (g.1 i / 2) + 1 = g.1 i := fun i => by
        obtain ⟨m, hm⟩ := g.2.1 i
        omega
      have h := OMA.sumsq179742 k (fun i => g.1 i / 2)
      simp only [hg, g.2.2] at h
      beta_reduce
      omega⟩
    left_inv := fun f => by
      apply Subtype.ext
      funext i
      simp only
      omega
    right_inv := fun g => by
      apply Subtype.ext
      funext i
      simp only
      obtain ⟨m, hm⟩ := g.2.1 i
      omega }

theorem OMA.solution : type_of% @OMA.S_mo_179742.main := by
  intro n k
  exact ⟨⟨OMA.equiv179742 n k⟩, Nat.card_congr (OMA.equiv179742 n k)⟩
