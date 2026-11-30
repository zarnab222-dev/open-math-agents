import OMAStatements.S_mo_340012
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_340012.main := by
  intro L _ γ r a0 a1 b0 b1 h2 hr hr0
  subst hr
  unfold OMA.S_mo_340012.Eset OMA.S_mo_340012.aE OMA.S_mo_340012.bE OMA.S_mo_340012.aE1
    OMA.S_mo_340012.bE1 OMA.S_mo_340012.Wset
  have h2r : (2 : L) * r ≠ 0 := mul_ne_zero h2 hr0
  refine ⟨fun x0 y0 x1 y1 h0 h1 => ⟨?_, ?_⟩, fun u0 u1 v0 v1 hW => ⟨?_, ?_, ?_⟩⟩
  · have hx0 : x0 = (x0 + x1) / 2 + r * ((x0 - x1) / (2 * r)) := by field_simp; ring
    have hx1 : x1 = (x0 + x1) / 2 - r * ((x0 - x1) / (2 * r)) := by field_simp; ring
    have hy0 : y0 = (y0 + y1) / 2 + r * ((y0 - y1) / (2 * r)) := by field_simp; ring
    have hy1 : y1 = (y0 + y1) / 2 - r * ((y0 - y1) / (2 * r)) := by field_simp; ring
    generalize (x0 + x1) / 2 = u0 at hx0 hx1 ⊢
    generalize (x0 - x1) / (2 * r) = u1 at hx0 hx1 ⊢
    generalize (y0 + y1) / 2 = v0 at hy0 hy1 ⊢
    generalize (y0 - y1) / (2 * r) = v1 at hy0 hy1 ⊢
    subst hx0 hx1 hy0 hy1
    constructor
    · apply mul_left_cancel₀ h2
      linear_combination h0 + h1
    · apply mul_left_cancel₀ h2r
      linear_combination h0 - h1
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  · linear_combination hW.1 + r * hW.2
  · linear_combination hW.1 - r * hW.2
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
