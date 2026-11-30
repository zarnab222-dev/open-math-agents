import OMAStatements.S_mo_266008
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_266008.main := by
  intro S f Y hS hY
  refine le_trans ?_ hY
  apply Finset.prod_le_prod
  · intro p hp
    obtain ⟨hpr, h0, h1⟩ := hS p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
    have : f p / p ≤ f p := div_le_self h0 hp1
    have : 0 < 1 - f p / p := by linarith
    exact inv_nonneg.mpr this.le
  · intro p hp
    obtain ⟨hpr, h0, h1⟩ := hS p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
    have : f p / p ≤ f p := div_le_self h0 hp1
    apply inv_anti₀
    · linarith
    · linarith
