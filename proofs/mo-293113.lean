import OMAStatements.S_mo_293113
import Mathlib

open OMA.S_mo_293113

theorem OMA.mo293113_R_mem :
    !![(3 / 5 : ℂ), 4 / 5; -4 / 5, 3 / 5] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, map_div₀, map_ofNat, Complex.ext_iff] <;> norm_num
  · simp [Matrix.det_fin_two]
    norm_num

theorem OMA.mo293113_C_mem :
    !![(3 / 5 : ℂ), 4 / 5 * Complex.I; 4 / 5 * Complex.I, 3 / 5] ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, map_div₀, map_ofNat, Complex.ext_iff] <;> norm_num
  · simp [Matrix.det_fin_two, Complex.ext_iff]
    norm_num

theorem OMA.solution : type_of% @OMA.S_mo_293113.main := by
  refine ⟨?_, ?_⟩
  · intro N hN g
    let f : Option (Fin N) → Matrix (Fin 2) (Fin 2) ℂ := fun o =>
      o.elim 1 (fun a => (g a : Matrix (Fin 2) (Fin 2) ℂ) * E 0 * star (g a : Matrix (Fin 2) (Fin 2) ℂ))
    have hsub : Submodule.span ℂ (ops g) ≤ Submodule.span ℂ (Set.range f) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨i, a⟩, rfl⟩
      have h0 : f (some a) ∈ Submodule.span ℂ (Set.range f) := Submodule.subset_span ⟨some a, rfl⟩
      have h1 : f none ∈ Submodule.span ℂ (Set.range f) := Submodule.subset_span ⟨none, rfl⟩
      fin_cases i
      · exact h0
      · have hu : (g a : Matrix (Fin 2) (Fin 2) ℂ) * star (g a : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
          Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup (g a).2)
        have hE : E 1 = 1 - E 0 := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [E, Matrix.one_apply]
        have : (g a : Matrix (Fin 2) (Fin 2) ℂ) * E 1 * star (g a : Matrix (Fin 2) (Fin 2) ℂ) =
            f none - f (some a) := by
          simp only [f, Option.elim, hE, mul_sub, sub_mul, mul_one, hu]
        simp only [Fin.mk_one, Fin.isValue]
        rw [this]
        exact Submodule.sub_mem _ h1 h0
    have h1 := Submodule.finrank_mono hsub
    have h2 : Module.finrank ℂ (Submodule.span ℂ (Set.range f)) ≤ N + 1 := by
      have := finrank_range_le_card (R := ℂ) f
      simpa [Set.finrank] using this
    omega
  · let g0 : SU2 := 1
    let R : SU2 := ⟨_, OMA.mo293113_R_mem⟩
    let C : SU2 := ⟨_, OMA.mo293113_C_mem⟩
    refine ⟨![g0, R, C], ?_⟩
    set S := Submodule.span ℂ (ops ![g0, R, C]) with hS
    have hmem : ∀ i a, (((![g0, R, C] a : SU2)) : Matrix (Fin 2) (Fin 2) ℂ) * E i *
        star ((![g0, R, C] a : SU2) : Matrix (Fin 2) (Fin 2) ℂ) ∈ S :=
      fun i a => Submodule.subset_span ⟨(i, a), rfl⟩
    have h00 : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) ∈ S := by
      have := hmem 0 0
      simpa [g0, E] using this
    have h11 : Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) ∈ S := by
      have := hmem 1 0
      simpa [g0, E] using this
    have hR : !![(9 / 25 : ℂ), -12 / 25; -12 / 25, 16 / 25] ∈ S := by
      have h := hmem 0 1
      have e : (((![g0, R, C] 1 : SU2)) : Matrix (Fin 2) (Fin 2) ℂ) * E 0 *
          star ((![g0, R, C] 1 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
          !![(9 / 25 : ℂ), -12 / 25; -12 / 25, 16 / 25] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [R, E, Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_ofNat, Matrix.single_apply, Matrix.vecMul, dotProduct] <;>
          norm_num
      rwa [e] at h
    have hC : !![(9 / 25 : ℂ), -12 / 25 * Complex.I; 12 / 25 * Complex.I, 16 / 25] ∈ S := by
      have h := hmem 0 2
      have e : (((![g0, R, C] 2 : SU2)) : Matrix (Fin 2) (Fin 2) ℂ) * E 0 *
          star ((![g0, R, C] 2 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
          !![(9 / 25 : ℂ), -12 / 25 * Complex.I; 12 / 25 * Complex.I, 16 / 25] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [C, E, Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_ofNat, Matrix.single_apply, Matrix.vecMul, dotProduct,
            Complex.ext_iff] <;>
          norm_num
      rwa [e] at h
    have h01 : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) ∈ S := by
      have e : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) =
          (-(25 / 24) : ℂ) • !![(9 / 25 : ℂ), -12 / 25; -12 / 25, 16 / 25] +
          ((25 / 24 : ℂ) * Complex.I) • !![(9 / 25 : ℂ), -12 / 25 * Complex.I; 12 / 25 * Complex.I, 16 / 25] +
          ((9 - 9 * Complex.I) / 24) • Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) +
          ((16 - 16 * Complex.I) / 24) • Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply, Complex.ext_iff] <;> norm_num
      rw [e]
      exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ hR) (S.smul_mem _ hC)) (S.smul_mem _ h00))
        (S.smul_mem _ h11)
    have h10 : Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ) ∈ S := by
      have e : Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ) =
          (-(25 / 24) : ℂ) • !![(9 / 25 : ℂ), -12 / 25; -12 / 25, 16 / 25] +
          (-(25 / 24 : ℂ) * Complex.I) • !![(9 / 25 : ℂ), -12 / 25 * Complex.I; 12 / 25 * Complex.I, 16 / 25] +
          ((9 + 9 * Complex.I) / 24) • Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) +
          ((16 + 16 * Complex.I) / 24) • Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply, Complex.ext_iff] <;> norm_num
      rw [e]
      exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ hR) (S.smul_mem _ hC)) (S.smul_mem _ h00))
        (S.smul_mem _ h11)
    have htop : S = ⊤ := by
      rw [eq_top_iff]
      intro M _
      rw [Matrix.matrix_eq_sum_single M]
      refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
      rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℂ) by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]]
      apply S.smul_mem
      fin_cases i <;> fin_cases j
      · exact h00
      · exact h01
      · exact h10
      · exact h11
    rw [htop, finrank_top, Module.finrank_matrix]
    simp
