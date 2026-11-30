import OMAStatements.S_mo_57440
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_57440.main := by
  intro q
  refine ⟨?_, ?_⟩
  · intro S hS
    by_contra hlt
    push_neg at hlt
    have h1 : (S.image Prod.fst).card < q := lt_of_le_of_lt Finset.card_image_le hlt
    have h2 : (S.image Prod.snd).card < q := lt_of_le_of_lt Finset.card_image_le hlt
    have e1 : ∃ r : Fin q, r ∉ S.image Prod.fst := by
      by_contra h
      push_neg at h
      have : (Finset.univ : Finset (Fin q)) ⊆ S.image Prod.fst := fun r _ => h r
      have := Finset.card_le_card this
      simp at this
      omega
    have e2 : ∃ c : Fin q, c ∉ S.image Prod.snd := by
      by_contra h
      push_neg at h
      have : (Finset.univ : Finset (Fin q)) ⊆ S.image Prod.snd := fun r _ => h r
      have := Finset.card_le_card this
      simp at this
      omega
    obtain ⟨r, hr⟩ := e1
    obtain ⟨c, hc⟩ := e2
    obtain ⟨y, hy, h⟩ := hS (r, c)
    rcases h with h | h
    · exact hr (Finset.mem_image.mpr ⟨y, hy, h.symm⟩)
    · exact hc (Finset.mem_image.mpr ⟨y, hy, h.symm⟩)
  · refine ⟨Finset.univ.image (fun i : Fin q => (i, i)), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg Prod.fst h)]
      simp
    · intro x
      exact ⟨(x.1, x.1), Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, rfl⟩, Or.inl rfl⟩
