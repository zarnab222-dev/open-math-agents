import OMAStatements.S_mo_251511
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_251511.main := by
  intro x
  have ht : 0 < Real.exp (x / 2) := Real.exp_pos _
  have htt : Real.exp x = Real.exp (x / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hpt : ∀ a : ℝ, (gaussianReal 0 1) {a} = 0 := fun a =>
    gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton)
  have hA : {z : ℝ | Real.log (z ^ 2) ≤ x} =ᵐ[gaussianReal 0 1]
      Set.Icc (-Real.exp (x / 2)) (Real.exp (x / 2)) := by
    rw [Filter.eventuallyEq_set]
    have h0 : ∀ᵐ z ∂(gaussianReal 0 1), z ≠ 0 := by
      rw [ae_iff]
      simpa using hpt 0
    filter_upwards [h0] with z hz
    simp only [Set.mem_setOf_eq, Set.mem_Icc]
    rw [Real.log_le_iff_le_exp (lt_of_le_of_ne (sq_nonneg z) (Ne.symm (pow_ne_zero 2 hz))), htt,
      sq_le_sq, abs_of_pos ht, abs_le]
  rw [measureReal_congr hA]
  haveI : NoAtoms (gaussianReal 0 1) := ⟨hpt⟩
  set t := Real.exp (x / 2) with htdef
  have hsplit : (gaussianReal 0 1).real (Set.Iic t) =
      (gaussianReal 0 1).real (Set.Iio (-t)) + (gaussianReal 0 1).real (Set.Icc (-t) t) := by
    rw [← Set.Iio_union_Icc_eq_Iic (by linarith : -t ≤ t)]
    exact measureReal_union (Set.disjoint_left.mpr fun a ha hb => absurd hb.1 (not_le.mpr ha))
      measurableSet_Icc
  have hm : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hsym : (gaussianReal 0 1).real (Set.Iio (-t)) = (gaussianReal 0 1).real (Set.Ioi t) := by
    conv_lhs => rw [← hm]
    rw [map_measureReal_apply measurable_neg measurableSet_Iio]
    congr 1
    ext z
    simp
  have hcompl : (gaussianReal 0 1).real (Set.Ioi t) = 1 - (gaussianReal 0 1).real (Set.Iic t) := by
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [cdf_eq_real]
  linarith
