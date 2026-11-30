import OMAStatements.S_mo_197878
import Mathlib

theorem OMA.mo197878_ball (L r y : ℝ) (h1 : r ≤ y) (h2 : y ≤ L - r) :
    Metric.closedBall y r ⊆ Set.Icc (0 : ℝ) L := by
  intro z hz
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hz
  constructor <;> linarith [hz.1, hz.2]

theorem OMA.solution : type_of% @OMA.S_mo_197878.main := by
  intro L r hr hL
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases hx with ⟨hx0, hxL⟩
    by_cases h1 : x < r
    · refine ⟨r, ⟨hr, by linarith⟩, OMA.mo197878_ball L r r le_rfl (by linarith), ?_⟩
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
    · by_cases h2 : L - r < x
      · refine ⟨L - r, ⟨by linarith, by linarith⟩,
          OMA.mo197878_ball L r (L - r) (by linarith) le_rfl, ?_⟩
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith
      · refine ⟨x, ⟨hx0, hxL⟩, OMA.mo197878_ball L r x (by linarith) (by linarith), ?_⟩
        rw [dist_self]
        exact hr
  · intro y _ hy
    have hm : y - r ∈ Metric.closedBall y r := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith
    have := (hy hm).1
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
    linarith
