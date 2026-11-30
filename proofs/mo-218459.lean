import OMAStatements.S_mo_218459
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_218459.main := by
  intro Pprev Pn P Aprev An A F _ _ _ _ _ _ _ i q δprev δn δ φ ιprev ιn πprev πn
    hi_inj hexact_iq hq_surj hδn_bij hδprev hδn hcomplex hprev hπprev_ιprev hπn_ιn hιprev_πn
  intro a
  constructor
  · intro ha
    obtain ⟨c, hc⟩ := hδn_bij.2 (πn a)
    obtain ⟨p, rfl⟩ := hq_surj c
    have h1 : πn (δ p) = δn (q p) := DFunLike.congr_fun hδn p
    have h2 : πn (a - δ p) = 0 := by rw [map_sub, h1, hc, sub_self]
    obtain ⟨a', ha'⟩ := (hιprev_πn (a - δ p)).1 h2
    have h3 : φ (δ p) = 0 := DFunLike.congr_fun hcomplex p
    have h4 : (φ.comp ιprev) a' = 0 := by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, ha', map_sub, ha, h3, sub_self]
    obtain ⟨p', hp'⟩ := (hprev a').1 h4
    have h5 : δ (i p') = ιprev (δprev p') := DFunLike.congr_fun hδprev p'
    refine ⟨p + i p', ?_⟩
    rw [map_add, h5, hp', ha']
    abel
  · rintro ⟨p, rfl⟩
    exact DFunLike.congr_fun hcomplex p
