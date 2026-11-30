import OMAStatements.S_mo_309500
import Mathlib

open OMA.S_mo_309500

def OMA.r309500_chk (a b c d e f : ℕ) : Bool :=
  decide ((Adm a b c ∧ Adm a e f ∧ Adm d b f ∧ Adm d e c) →
    (Adm a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) ∧
      Adm a ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f) ∧
      Adm d ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - f) ∧
      Adm d ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - c)) ∧
    triSq a b c * triSq a e f * triSq d b f * triSq d e c =
      triSq a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) *
        triSq a ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f) *
        triSq d ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - f) *
        triSq d ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - c) ∧
    racahSum a b c d e f =
      racahSum a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) d
        ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.r309500_all : ∀ a < 5, ∀ b < 5, ∀ c < 5, ∀ d < 5, ∀ e < 5, ∀ f < 5,
    OMA.r309500_chk a b c d e f = true := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_309500.main := by
  intro a b c d e f ha hb hc hd he hf h1 h2 h3 h4
  have hk := of_decide_eq_true (OMA.r309500_all a (by omega) b (by omega) c (by omega) d (by omega)
    e (by omega) f (by omega))
  obtain ⟨hadm, hp, hr⟩ := hk ⟨h1, h2, h3, h4⟩
  unfold sixj
  rw [if_pos ⟨h1, h2, h3, h4⟩, if_pos hadm, hp, hr]
