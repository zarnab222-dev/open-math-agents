import OMAStatements.S_mo_462837
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_462837.main := by
  intro t ht
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v⟩ h hz
    simp only [OMA.S_mo_462837.fiberEquation, OMA.S_mo_462837.coordinate] at h hz
    have : (1 : ℂ) = 0 := by
      linear_combination (1 - 2*t*(u - t*v)) * hz + 4*t^2 * h
    exact one_ne_zero this
  · intro z hz
    refine ⟨((z^2 - 1) / (4*t*z), (z-1)^2 / (4*t^2*z)), ⟨?_, ?_⟩, ?_⟩
    · simp only [OMA.S_mo_462837.fiberEquation]
      field_simp
      ring
    · simp only [OMA.S_mo_462837.coordinate]
      field_simp
      ring
    · rintro ⟨u, v⟩ ⟨h, hc⟩
      simp only [OMA.S_mo_462837.fiberEquation, OMA.S_mo_462837.coordinate] at h hc
      have hA : u + t*v = (z-1)/(2*t) := by
        rw [eq_div_iff (by simpa using ht)]
        linear_combination hc
      have hB : u - t*v = (u + t*v)/z := by
        rw [eq_div_iff hz]
        linear_combination (-(u - t*v)) * hc + 2*t*h
      have hu : u = ((u + t*v) + (u - t*v))/2 := by ring
      have hv : v = ((u + t*v) - (u - t*v))/(2*t) := by
        field_simp
        ring
      rw [hB, hA] at hu hv
      refine Prod.ext ?_ ?_
      · simp only
        rw [hu]
        field_simp
        ring
      · simp only
        rw [hv]
        field_simp
        ring
