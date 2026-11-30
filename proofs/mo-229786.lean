import OMAStatements.S_mo_229786
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_229786.main := by
  intro Ω m0 μ _ 𝓕 f hf n ε
  have hsub : Submartingale (f ⊔ 0) 𝓕 μ := hf.submartingale.pos
  have hnn : (0 : ℕ → Ω → ℝ) ≤ f ⊔ 0 := le_sup_right
  have key : ∀ ω, OMA.S_mo_229786.windowMax f n ω ≤
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => (f ⊔ (0 : ℕ → Ω → ℝ)) k ω) := by
    intro ω
    unfold OMA.S_mo_229786.windowMax
    apply Finset.sup'_le
    intro k hk
    have hkr : k ∈ Finset.range (n + 1) := by
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    refine Finset.le_sup'_of_le _ hkr ?_
    simp only [Pi.sup_apply, Pi.zero_apply]
    exact le_sup_left
  refine le_trans ?_ (maximal_ineq hsub hnn n)
  gcongr ε * ?_
  apply measure_mono
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  exact le_trans hω (key ω)
