import OMAStatements.S_mo_285932
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_285932.main := by
  intro Ω _ P _ n k _ hk hkn X Y hXm hYm hX01 hY01 hXP hYP hind
  have hE : ∀ Z : Ω → ℝ, Measurable Z → (∀ ω, Z ω = 0 ∨ Z ω = 1) →
      P (Z ⁻¹' {1}) = ENNReal.ofReal (1 / k) → ∫ ω, Z ω ∂P = 1 / k := by
    intro Z hZ h01 hP
    have hZeq : Z = (Z ⁻¹' {1}).indicator 1 := by
      funext ω
      rcases h01 ω with h | h
      · simp [Set.indicator_apply, h]
      · simp [Set.indicator_apply, h]
    rw [hZeq, integral_indicator_one (hZ (measurableSet_singleton 1))]
    rw [Measure.real, hP, ENNReal.toReal_ofReal (by positivity)]
  have hEX : ∀ i, ∫ ω, X i ω ∂P = 1 / k := fun i => hE _ (hXm i) (hX01 i) (hXP i)
  have hEY : ∀ i, ∫ ω, Y i ω ∂P = 1 / k := fun i => hE _ (hYm i) (hY01 i) (hYP i)
  have hInd : ∀ i m, ∫ ω, X i ω * Y m ω ∂P = 1 / k * (1 / k) := by
    intro i m
    have hi : ProbabilityTheory.IndepFun (X i) (Y m) P :=
      hind.indepFun (i := Sum.inl i) (j := Sum.inr m) (by simp)
    rw [hi.integral_fun_mul_eq_mul_integral (hXm i).aestronglyMeasurable
      (hYm m).aestronglyMeasurable, hEX, hEY]
  have hint : ∀ i m, Integrable (fun ω => X i ω * Y m ω) P := by
    intro i m
    refine Integrable.of_bound ((hXm i).mul (hYm m)).aestronglyMeasurable 1
      (ae_of_all _ (fun ω => ?_))
    rcases hX01 i ω with h | h <;> rcases hY01 m ω with h' | h' <;> simp [h, h']
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hint _ _))]
  have hrow : ∀ i : ZMod n, ∫ ω, ∑ j ∈ Finset.range k, X i ω * Y (i + (j : ZMod n)) ω ∂P
      = k * (1 / k * (1 / k)) := by
    intro i
    rw [integral_finset_sum _ (fun j _ => hint _ _),
      Finset.sum_congr rfl (fun j _ => hInd i _), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun i _ => hrow i), Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp
