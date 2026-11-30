import OMAStatements.S_mo_355197
import Mathlib

open LieAlgebra.SpecialLinear

theorem OMA.P355197.mem (M : Matrix (Fin 2) (Fin 2) ℂ) (h : M 0 0 + M 1 1 = 0) :
    M ∈ sl (Fin 2) ℂ := by
  apply LinearMap.mem_ker.2
  simpa [Matrix.trace_fin_two] using h

theorem OMA.P355197.tr (X : sl (Fin 2) ℂ) : X.val 0 0 + X.val 1 1 = 0 := by
  have := LinearMap.mem_ker.1 X.2
  simpa [Matrix.trace_fin_two] using this

theorem OMA.solution : type_of% @OMA.S_mo_355197.main := by
  intro α hα
  let E : sl (Fin 2) ℂ := ⟨!![0, 1; 0, 0], OMA.P355197.mem _ (by simp)⟩
  let F : sl (Fin 2) ℂ := ⟨!![0, 0; 1, 0], OMA.P355197.mem _ (by simp)⟩
  let H : sl (Fin 2) ℂ := ⟨!![1, 0; 0, -1], OMA.P355197.mem _ (by simp)⟩
  have cEF : (α E).val * !![0, 0; 1, 0] - !![0, 0; 1, 0] * (α E).val +
      (!![0, 1; 0, 0] * (α F).val - (α F).val * !![0, 1; 0, 0]) = 0 :=
    congrArg Subtype.val (hα E F)
  have cEH : (α E).val * !![1, 0; 0, -1] - !![1, 0; 0, -1] * (α E).val +
      (!![0, 1; 0, 0] * (α H).val - (α H).val * !![0, 1; 0, 0]) = 0 :=
    congrArg Subtype.val (hα E H)
  have cFH : (α F).val * !![1, 0; 0, -1] - !![1, 0; 0, -1] * (α F).val +
      (!![0, 0; 1, 0] * (α H).val - (α H).val * !![0, 0; 1, 0]) = 0 :=
    congrArg Subtype.val (hα F H)
  have tE := OMA.P355197.tr (α E)
  have tF := OMA.P355197.tr (α F)
  have tH := OMA.P355197.tr (α H)
  have a1 := congrFun (congrFun cEF 0) 0
  have a2 := congrFun (congrFun cEF 0) 1
  have a3 := congrFun (congrFun cEF 1) 0
  have b1 := congrFun (congrFun cEH 0) 0
  have b2 := congrFun (congrFun cEH 0) 1
  have b3 := congrFun (congrFun cEH 1) 0
  have d1 := congrFun (congrFun cFH 0) 0
  have d2 := congrFun (congrFun cFH 0) 1
  have d3 := congrFun (congrFun cFH 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] at a1 a2 a3 b1 b2 b3 d1 d2 d3
  have zE : α E = 0 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> grind
  have zF : α F = 0 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> grind
  have zH : α H = 0 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> grind
  apply LinearMap.ext
  intro X
  have hX : X = (X.val 0 1) • E + (X.val 1 0) • F + (X.val 0 0) • H := by
    apply Subtype.ext
    have t := OMA.P355197.tr X
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, F, H] <;> linear_combination t
  rw [hX, map_add, map_add, map_smul, map_smul, map_smul, zE, zF, zH]
  simp
