import OMAStatements.S_mo_307081
import Mathlib

namespace OMA.B307081

open OMA.S_mo_307081 Polynomial

theorem coeff_gen (p : ℕ) (s : Finset (Fin p)) (i : Fin p) :
    (genPoly p s).coeff i.val = if i ∈ s then 1 else 0 := by
  unfold genPoly
  rw [finset_sum_coeff]
  simp only [coeff_X_pow, Fin.val_inj]
  rw [Finset.sum_ite_eq]

theorem eval_gen (p : ℕ) (s : Finset (Fin p)) : (genPoly p s).eval 1 = s.card := by
  unfold genPoly
  simp [eval_finset_sum]

theorem deg_gen (p : ℕ) (s : Finset (Fin p)) : (genPoly p s).natDegree ≤ p - 1 := by
  unfold genPoly
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_X_pow_le _).trans (by omega)

end OMA.B307081

open OMA.S_mo_307081 OMA.B307081 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_307081.main := by
  intro p n hp hodd X Y hX hY hXY
  have hne : genPoly p X - genPoly p Y ≠ 0 := by
    have : ¬ X ⊆ Y := by
      intro hs
      exact hXY (Finset.eq_of_subset_of_card_le hs (by omega))
    obtain ⟨i, hiX, hiY⟩ := Finset.not_subset.mp this
    intro h0
    have := congrArg (fun q => q.coeff i.val) h0
    simp only [coeff_sub, coeff_gen, hiX, hiY, if_true, if_false, coeff_zero] at this
    norm_num at this
  constructor
  · rw [rootMultiplicity_pos hne]
    simp [IsRoot, eval_gen, hX, hY]
  · classical
    rw [← count_roots]
    calc Multiset.count 1 (genPoly p X - genPoly p Y).roots
        ≤ Multiset.card (genPoly p X - genPoly p Y).roots := Multiset.count_le_card _ _
      _ ≤ (genPoly p X - genPoly p Y).natDegree := card_roots' _
      _ ≤ max (genPoly p X).natDegree (genPoly p Y).natDegree := natDegree_sub_le _ _
      _ ≤ p - 1 := max_le (deg_gen p X) (deg_gen p Y)
      _ < p := by have := hp.pos; omega
