import OMAStatements.S_mo_360554
import Mathlib

open MeasureTheory OMA.S_mo_360554

theorem OMA.mo360554_emb (k : ℕ) :
    MeasurableEmbedding (fun x : Fin k → ℝ => (⟨k, x⟩ : Config)) where
  injective := by
    intro a b h
    simpa using h
  measurable := by
    intro s hs
    exact (MeasurableSpace.measurableSet_iInf.mp hs) k
  measurableSet_image' := by
    intro t ht
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro j
    show MeasurableSet (Sigma.mk (β := fun i : ℕ => Fin i → ℝ) j ⁻¹' _)
    by_cases h : j = k
    · subst h
      rwa [Set.preimage_image_eq _ sigma_mk_injective]
    · convert MeasurableSet.empty
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro y _ hy
      exact h (congrArg Sigma.fst hy).symm

theorem OMA.solution : type_of% @OMA.S_mo_360554.main := by
  intro r T τ n _ _
  unfold scanMeasure
  rw [Measure.sum_apply_of_countable]
  congr 1
  funext k
  rw [Measure.smul_apply, (OMA.mo360554_emb k).map_apply, smul_eq_mul]
  rfl
