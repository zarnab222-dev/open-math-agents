import OMAStatements.S_mo_460641
import Mathlib

open CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_460641.main := by
  intro X Y f _ _ η hη _hf
  have hcl : closure (f ⁻¹' ({η} : Set Y)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hspec : η ⤳ f x := hη.specializes (Set.mem_univ _)
    obtain ⟨x', hx', hfx'⟩ := Flat.generalizingMap f hspec
    have hx : x ∈ closure {x'} := specializes_iff_mem_closure.mp hx'
    exact closure_mono (Set.singleton_subset_iff.mpr (show x' ∈ f ⁻¹' ({η} : Set Y) from hfx')) hx
  intro U
  have hU : U = ∅ := by simp [U, hcl]
  rw [hU]
  refine ⟨isOpen_empty, ?_⟩
  intro h
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  simpa using h y
