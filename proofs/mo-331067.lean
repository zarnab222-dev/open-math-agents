import OMAStatements.S_mo_331067
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331067.main) := by
  intro h
  let π : ℝ →+ AddCircle (1:ℝ) := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
  let H : AddSubgroup (AddCircle (1:ℝ)) :=
    AddSubgroup.map π (Rat.castHom ℝ).toAddMonoidHom.range
  have hcoe : (H : Set (AddCircle (1:ℝ))) = π '' Set.range ((↑) : ℚ → ℝ) := by
    ext z
    simp [H]
  have hπc : Continuous π := continuous_quotient_mk'
  have hπd : DenseRange π := (QuotientAddGroup.mk'_surjective _).denseRange
  have hH : Dense (H : Set (AddCircle (1:ℝ))) := by
    rw [hcoe]
    exact hπd.dense_image hπc Rat.denseRange_cast
  have hT : Dense ((⊤ : AddSubgroup (AddCircle (1:ℝ))) : Set (AddCircle (1:ℝ))) := by
    rw [AddSubgroup.coe_top]
    exact dense_univ
  obtain ⟨e⟩ := h H ⊤ hH hT
  haveI : Subsingleton (AddCircle (1:ℝ) ⧸ (⊤ : AddSubgroup (AddCircle (1:ℝ)))) :=
    QuotientAddGroup.subsingleton_quotient_top
  have h0 : (QuotientAddGroup.mk (π (Real.sqrt 2)) : AddCircle (1:ℝ) ⧸ H) = 0 :=
    e.injective (by rw [map_zero]; exact Subsingleton.elim _ _)
  rw [QuotientAddGroup.eq_zero_iff] at h0
  rw [← SetLike.mem_coe, hcoe] at h0
  obtain ⟨y, ⟨q, rfl⟩, hy⟩ := h0
  have hy' := (QuotientAddGroup.eq).mp hy
  rw [AddSubgroup.mem_zmultiples_iff] at hy'
  obtain ⟨k, hk⟩ := hy'
  rw [zsmul_eq_mul, mul_one] at hk
  exact irrational_sqrt_two ⟨(q + k : ℚ), by push_cast; linarith⟩
