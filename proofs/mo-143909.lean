import OMAStatements.S_mo_143909
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_143909.main := by
  intro G _
  classical
  refine ⟨fun h a b => ?_, ⟨fun h H hH => ?_, fun h a b => ?_⟩⟩
  · obtain ⟨c, n, m, rfl, rfl⟩ := h a b
    rw [← zpow_add, ← zpow_add, add_comm]
  · obtain ⟨S, hS⟩ := hH
    have key : ∀ T : Finset G, ∃ c : G, Subgroup.closure (T : Set G) ≤ Subgroup.zpowers c := by
      intro T
      induction T using Finset.induction_on with
      | empty => exact ⟨1, by simp⟩
      | insert a T _ ih =>
        obtain ⟨d, hd⟩ := ih
        obtain ⟨c, n, m, ha, hdc⟩ := h a d
        refine ⟨c, ?_⟩
        rw [Subgroup.closure_le]
        intro x hx
        rw [Finset.coe_insert] at hx
        rcases hx with rfl | hx
        · exact Subgroup.mem_zpowers_iff.mpr ⟨n, ha.symm⟩
        · have h1 : x ∈ Subgroup.zpowers d := hd (Subgroup.subset_closure hx)
          have h2 : Subgroup.zpowers d ≤ Subgroup.zpowers c :=
            Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers_iff.mpr ⟨m, hdc.symm⟩)
          exact h2 h1
    obtain ⟨c, hc⟩ := key S
    rw [hS] at hc
    exact Subgroup.isCyclic_of_le hc
  · have hfg : (Subgroup.closure ({a, b} : Set G)).FG := ⟨{a, b}, by simp⟩
    have hcyc := h _ hfg
    obtain ⟨g, hg⟩ := @IsCyclic.exists_generator _ _ hcyc
    have ha : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
    have hb : b ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨a, ha⟩)
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨b, hb⟩)
    refine ⟨(g : G), n, m, ?_, ?_⟩
    · have := congrArg Subtype.val hn
      simpa using this.symm
    · have := congrArg Subtype.val hm
      simpa using this.symm
