import OMAStatements.S_mo_264814
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_264814.main := by
  intro a d n hd
  have key : ((Finset.range (n+1)).product (Finset.range (n+1))).image
      (fun ij : ℕ × ℕ => (a+d*ij.1)+(a+d*ij.2)) =
      (Finset.range (2*n+1)).image (fun s : ℕ => 2*a + d*(s:ℤ)) := by
    ext v
    simp only [Finset.product_eq_sprod, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
      refine ⟨i + j, by omega, ?_⟩
      push_cast
      ring
    · rintro ⟨s, hs, rfl⟩
      by_cases h : s ≤ n
      · refine ⟨s, 0, ⟨by omega, by omega⟩, ?_⟩
        push_cast
        ring
      · refine ⟨n, s - n, ⟨by omega, by omega⟩, ?_⟩
        rw [Nat.cast_sub (by omega)]
        ring
  rw [key, Finset.card_image_of_injective, Finset.card_range]
  intro s t hst
  simp only at hst
  have : d * (s:ℤ) = d * (t:ℤ) := by linarith
  have := mul_left_cancel₀ (ne_of_gt hd) this
  exact_mod_cast this
