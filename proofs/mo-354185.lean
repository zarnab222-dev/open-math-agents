import OMAStatements.S_mo_354185
import Mathlib

open OMA.S_mo_354185

theorem OMA.solution : type_of% @OMA.S_mo_354185.main := by
  intro U V pair z f x₀ hz hmin
  have hconj0 : fenchelConjugate pair f z = ((-f x₀ : ℝ) : EReal) := by
    unfold fenchelConjugate
    apply le_antisymm
    · apply iSup_le
      intro x
      rw [hz]
      exact EReal.coe_le_coe_iff.2 (by linarith [hmin x])
    · apply le_iSup_of_le x₀
      rw [hz]
      exact EReal.coe_le_coe_iff.2 (by linarith)
  have hlow : ∀ x, ((f x₀ : ℝ) : EReal) ≤ fenchelBiconjugate pair f x := by
    intro x
    unfold fenchelBiconjugate
    apply le_iSup_of_le z
    rw [hconj0, hz, ← EReal.coe_sub]
    exact EReal.coe_le_coe_iff.2 (by linarith)
  have hup : fenchelBiconjugate pair f x₀ ≤ ((f x₀ : ℝ) : EReal) := by
    unfold fenchelBiconjugate
    apply iSup_le
    intro w
    have h1 : ((pair x₀ w - f x₀ : ℝ) : EReal) ≤ fenchelConjugate pair f w := by
      unfold fenchelConjugate
      exact le_iSup (fun x : U => ((pair x w - f x : ℝ) : EReal)) x₀
    calc ((pair x₀ w : ℝ) : EReal) - fenchelConjugate pair f w
        ≤ ((pair x₀ w : ℝ) : EReal) - ((pair x₀ w - f x₀ : ℝ) : EReal) :=
          EReal.sub_le_sub (le_refl _) h1
      _ = ((f x₀ : ℝ) : EReal) := by
          rw [← EReal.coe_sub]
          congr 1
          ring
  exact le_antisymm (iInf_le_of_le x₀ hup) (le_iInf hlow)
