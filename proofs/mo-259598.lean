import OMAStatements.S_mo_259598
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259598.main) := by
  intro h
  have hp : OMA.S_mo_259598.IsProbabilityMass (fun _ : Bool => (1 / 2 : ℝ)) := by
    refine ⟨fun _ => by norm_num, ?_⟩
    simp
  obtain ⟨c, h1, h2⟩ := h Bool (fun _ => 1 / 2) (fun _ => 1 / 2)
    (fun b => if b then 1 else 0) (1 / 2) hp hp (fun _ => by norm_num)
    (fun x y _ => le_refl _)
  have a1 := h1 true (by norm_num)
  have a2 := h2 false (by norm_num)
  norm_num at a1 a2
  linarith
