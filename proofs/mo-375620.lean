import OMAStatements.S_mo_375620
import Mathlib

open scoped MvPowerSeries.WithPiTopology

namespace OMA.B375620

open OMA.S_mo_375620

def pairJ (n : ℕ) : {J : Finset ℕ // J.card = 1 + 1} :=
  ⟨{0, n + 1}, by rw [Finset.card_pair (by omega)]⟩

theorem pairJ_inj : Function.Injective pairJ := by
  intro a b h
  have h2 : (n : ℕ) → n + 1 ∈ (pairJ n).val := fun n => by simp [pairJ]
  have ha := h2 a
  rw [h] at ha
  simp [pairJ] at ha
  omega

theorem coeff_term (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 1) (term 1 (pairJ n)) = -1 := by
  have hne : Finsupp.single (0 : ℕ) 1 ≠ Finsupp.single (n + 1) 1 := by
    intro h
    have := (Finsupp.single_left_inj (one_ne_zero)).1 h
    omega
  simp [term, pairJ, Finset.sum_pair (show (0 : ℕ) ≠ n + 1 by omega), MvPowerSeries.coeff_X, hne]

end OMA.B375620

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375620.main) := by
  rintro ⟨inner, e₁, h1, -, -⟩
  have hs := (MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.1 (h1 1))
    (Finsupp.single 0 1)
  have ht := hs.summable.tendsto_cofinite_zero
  rw [nhds_discrete, Filter.tendsto_pure, Filter.eventually_cofinite] at ht
  apply Set.infinite_of_injective_forall_mem OMA.B375620.pairJ_inj (fun n => ?_) ht
  simp only [Set.mem_setOf_eq]
  rw [OMA.B375620.coeff_term]
  decide
