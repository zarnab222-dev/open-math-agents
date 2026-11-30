import OMAStatements.S_mo_67270
import Mathlib

def OMA.mo67270A (p q : Fin 4 × Fin 2) : ℚ :=
  if q.2 = p.2 ∧ q.1 = p.1 + (if p.2 = 0 then 1 else 2) then 1 else 0

theorem OMA.mo67270_diag : ∀ i : Fin 4, ∀ r s : Fin 2, OMA.mo67270A (i, r) (i, s) = 0 := by
  unfold OMA.mo67270A
  decide +kernel

theorem OMA.mo67270_det : ∀ i j : Fin 4,
    OMA.mo67270A (i, 0) (j, 0) * OMA.mo67270A (i, 1) (j, 1) -
      OMA.mo67270A (i, 0) (j, 1) * OMA.mo67270A (i, 1) (j, 0) = 0 := by
  unfold OMA.mo67270A
  decide +kernel

theorem OMA.mo67270_inv : ∀ p q : Fin 4 × Fin 2,
    ∑ k, OMA.mo67270A p k * OMA.mo67270A q k = if p = q then 1 else 0 := by
  unfold OMA.mo67270A
  decide +kernel

def OMA.mo67270M : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℚ := OMA.mo67270A

theorem OMA.solution : type_of% @OMA.S_mo_67270.main := by
  refine ⟨OMA.mo67270M, Matrix.transpose OMA.mo67270M,
    OMA.mo67270_diag, ?_, ?_⟩
  · intro i j
    exact (Matrix.det_fin_two _).trans (OMA.mo67270_det i j)
  · ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact OMA.mo67270_inv p q
