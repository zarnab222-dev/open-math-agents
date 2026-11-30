import OMAStatements.S_mo_160648
import Mathlib

open MeasureTheory ProbabilityTheory OMA.S_mo_160648 in
theorem OMA.solution : type_of% @OMA.S_mo_160648.main := by
  intro Ω _ μ α p X W hX hΦ hWi hXm hWm hgm hmap hWlaw
  set g : Ω → ℝ := fun ω => X ω - normalCDF (α * X ω) + if W ω then (1 : ℝ) else 0 with hg
  have e1 : ∫ ω, g ω ∂μ = ∫ ω, X ω ∂μ := by
    have a1 := integral_map hgm.aemeasurable (aestronglyMeasurable_id (μ := Measure.map g μ))
    have a2 := integral_map hXm.aemeasurable (aestronglyMeasurable_id (μ := Measure.map X μ))
    rw [hmap] at a1
    exact a1.symm.trans a2
  have e2 : ∫ ω, g ω ∂μ = ∫ ω, X ω ∂μ - ∫ ω, normalCDF (α * X ω) ∂μ +
      ∫ ω, (if W ω then (1 : ℝ) else 0) ∂μ := by
    have i1 : ∫ ω, g ω ∂μ = ∫ ω, (X ω - normalCDF (α * X ω)) ∂μ +
        ∫ ω, (if W ω then (1 : ℝ) else 0) ∂μ := integral_add (hX.sub hΦ) hWi
    have i2 : ∫ ω, (X ω - normalCDF (α * X ω)) ∂μ =
        ∫ ω, X ω ∂μ - ∫ ω, normalCDF (α * X ω) ∂μ := integral_sub hX hΦ
    rw [i1, i2]
  have e3 : ∫ ω, (if W ω then (1 : ℝ) else 0) ∂μ = (p : ℝ) := by
    have hs : MeasurableSet (W ⁻¹' {true}) := hWm (measurableSet_singleton _)
    have : (fun ω => if W ω then (1 : ℝ) else 0) = (W ⁻¹' {true}).indicator 1 := by
      funext ω
      by_cases h : W ω <;> simp [h, Set.indicator]
    rw [this, integral_indicator_one hs, measureReal_def, ← Measure.map_apply hWm
      (measurableSet_singleton _), hWlaw, ← measureReal_def,
      bernoulliMeasure_real_apply p (measurableSet_singleton _)]
    simp
  linarith
