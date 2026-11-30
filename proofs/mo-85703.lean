import OMAStatements.S_mo_85703
import Mathlib

open OMA.S_mo_85703

theorem OMA.mo85703_key {α : Type} [DecidableEq α] (G : Finset α) (s : List α) (hs : s.Nodup)
    (i : ℕ) (hi : i < s.length) :
    s[i] ∈ G ↔ (G \ (s.take (i+1)).toFinset).card < (G \ (s.take i).toFinset).card := by
  have htk : s.take (i+1) = s.take i ++ [s[i]] := List.take_succ_eq_append_getElem hi
  have hnd : (s.take (i+1)).Nodup := hs.sublist (List.take_sublist _ _)
  rw [htk] at hnd
  have hnot : s[i] ∉ s.take i := by
    intro hm
    rw [List.nodup_append] at hnd
    exact hnd.2.2 _ hm _ (List.mem_singleton_self _) rfl
  rw [htk, List.toFinset_append]
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  rw [Finset.union_comm, ← Finset.insert_eq, Finset.sdiff_insert]
  constructor
  · intro hG
    apply Finset.card_erase_lt_of_mem
    rw [Finset.mem_sdiff, List.mem_toFinset]
    exact ⟨hG, hnot⟩
  · intro hlt
    by_contra hG
    rw [Finset.erase_eq_of_notMem (fun h => hG (Finset.mem_sdiff.mp h).1)] at hlt
    exact lt_irrefl _ hlt

theorem OMA.solution : type_of% @OMA.S_mo_85703.main := by
  intro N m k S Gce _ _
  classical
  refine ⟨(Finset.univ : Finset (Edge N)).toList, Finset.nodup_toList _, Finset.toList_toFinset _, ?_⟩
  intro G _ hcount
  ext e
  have hmem : e ∈ (Finset.univ : Finset (Edge N)).toList := Finset.mem_toList.mpr (Finset.mem_univ e)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  have h1 := hcount i
  have h2 := hcount (i+1)
  unfold redCountAfter at h1 h2
  have h1' : (G \ ((Finset.univ : Finset (Edge N)).toList.take i).toFinset).card =
      (Gce \ ((Finset.univ : Finset (Edge N)).toList.take i).toFinset).card := by
    convert h1
  have h2' : (G \ ((Finset.univ : Finset (Edge N)).toList.take (i+1)).toFinset).card =
      (Gce \ ((Finset.univ : Finset (Edge N)).toList.take (i+1)).toFinset).card := by
    convert h2
  rw [OMA.mo85703_key G _ (Finset.nodup_toList _) i hi,
    OMA.mo85703_key Gce _ (Finset.nodup_toList _) i hi, h1', h2']
