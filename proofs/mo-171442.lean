import OMAStatements.S_mo_171442
import Mathlib

open OMA.S_mo_171442

theorem OMA.solution : type_of% @OMA.S_mo_171442.main := by
  intro b hc hmono _ s
  have hint : ∀ u v : ℝ, IntervalIntegrable b MeasureTheory.volume u v :=
    fun u v => hc.intervalIntegrable u v
  have key : ∀ r : ℝ, b s * r - Psi b r ≤ b s * s - Psi b s := by
    intro r
    have hdiff : Psi b r - Psi b s = ∫ x in s..r, b x := by
      unfold Psi
      exact intervalIntegral.integral_interval_sub_left (hint 0 r) (hint 0 s)
    suffices h : b s * (r - s) ≤ ∫ x in s..r, b x by linarith
    rcases le_total s r with h | h
    · have := intervalIntegral.integral_mono_on h intervalIntegrable_const (hint s r)
        (fun x hx => hmono hx.1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    · have := intervalIntegral.integral_mono_on h (hint r s) intervalIntegrable_const
        (fun x hx => hmono hx.2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      rw [intervalIntegral.integral_symm]
      nlinarith
  have hsup : PsiStar b (b s) = b s * s - Psi b s := by
    unfold PsiStar
    apply le_antisymm
    · exact ciSup_le key
    · exact le_ciSup (f := fun r => b s * r - Psi b r) ⟨b s * s - Psi b s, by
        rintro _ ⟨r, rfl⟩
        exact key r⟩ s
  rw [hsup]
  ring
