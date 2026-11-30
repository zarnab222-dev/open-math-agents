import OMAStatements.S_mo_437730
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_437730.main := by
  intro d A hA
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun n => convexHull_mono (Set.subset_iUnion A n)
  · apply convexHull_min
    · exact Set.iUnion_mono fun n => subset_convexHull ℝ (A n)
    · apply Directed.convex_iUnion
      · intro i j
        refine ⟨max i j, convexHull_mono (hA (le_max_left i j)),
          convexHull_mono (hA (le_max_right i j))⟩
      · intro i
        exact convex_convexHull ℝ (A i)
