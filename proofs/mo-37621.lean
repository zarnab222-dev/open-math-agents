import OMAStatements.S_mo_37621
import Mathlib

namespace OMA.B37621

open OMA.S_mo_37621 Order

theorem mem_pair_left (a b : ZFSet.{0}) : {a} ∈ ZFSet.pair a b := by
  simp [ZFSet.pair]

theorem mem_pair_right (a b : ZFSet.{0}) : ({a, b} : ZFSet.{0}) ∈ ZFSet.pair a b := by
  simp [ZFSet.pair]

theorem rank_lt_pair_left (a b : ZFSet.{0}) : succ a.rank < (ZFSet.pair a b).rank := by
  have := ZFSet.rank_lt_of_mem (mem_pair_left a b)
  rwa [ZFSet.rank_singleton] at this

theorem rank_lt_pair_right (a b : ZFSet.{0}) : succ b.rank < (ZFSet.pair a b).rank := by
  have h1 := ZFSet.rank_lt_of_mem (mem_pair_right a b)
  rw [ZFSet.rank_pair] at h1
  exact lt_of_le_of_lt (le_max_right _ _) h1

theorem rank_pair_le (a b : ZFSet.{0}) (o : Ordinal) (ha : a.rank ≤ o) (hb : b.rank ≤ o) :
    (ZFSet.pair a b).rank ≤ succ (succ o) := by
  unfold ZFSet.pair
  rw [ZFSet.rank_pair, ZFSet.rank_singleton, ZFSet.rank_pair]
  have h1 : succ a.rank ≤ succ o := succ_le_succ ha
  have h2 : succ b.rank ≤ succ o := succ_le_succ hb
  apply max_le
  · exact succ_le_succ h1
  · exact succ_le_succ (max_le h1 h2)

theorem rank_pair_lt_omega (a b : ZFSet.{0}) (ha : a.rank < Ordinal.omega0)
    (hb : b.rank < Ordinal.omega0) : (ZFSet.pair a b).rank < Ordinal.omega0 := by
  have hm : max a.rank b.rank < Ordinal.omega0 := max_lt ha hb
  have h := rank_pair_le a b _ (le_max_left a.rank b.rank) (le_max_right a.rank b.rank)
  exact lt_of_le_of_lt h (Ordinal.isSuccLimit_omega0.succ_lt (Ordinal.isSuccLimit_omega0.succ_lt hm))

theorem natSet_rank (n : ℕ) : (natSet n).rank = n := by
  unfold natSet
  exact Ordinal.rank_toZFSet _

theorem natSet_inj : Function.Injective natSet := by
  intro a b h
  unfold natSet at h
  have := Ordinal.toZFSet_injective h
  exact_mod_cast this

theorem enc_inj : Function.Injective (fun z : ℤ => natSet (Encodable.encode z)) := by
  intro a b h
  exact Encodable.encode_injective (natSet_inj h)

theorem enc_rank (z : ℤ) : ((fun z : ℤ => natSet (Encodable.encode z)) z).rank < Ordinal.omega0 := by
  show (natSet _).rank < _
  rw [natSet_rank]
  exact Ordinal.nat_lt_omega0 _

theorem range_rank_le {α : Type} (f : α → ZFSet.{0}) (hf : ∀ i, (f i).rank < Ordinal.omega0) :
    (ZFSet.range f).rank ≤ Ordinal.omega0 := by
  rw [ZFSet.rank_le_iff]
  intro y hy
  obtain ⟨i, rfl⟩ := ZFSet.mem_range.1 hy
  exact hf i

theorem graph_rank_le (f : ℤ → ℤ → ℤ) : (graph (fun z : ℤ => natSet (Encodable.encode z)) f).rank ≤ Ordinal.omega0 := by
  unfold graph
  apply range_rank_le
  intro p
  exact rank_pair_lt_omega _ _ (rank_pair_lt_omega _ _ (enc_rank _) (enc_rank _)) (enc_rank _)

theorem record_enc_le : (record (fun z : ℤ => natSet (Encodable.encode z))).rank ≤ succ (succ (succ (succ Ordinal.omega0))) := by
  unfold record
  apply rank_pair_le
  · exact (range_rank_le (fun z : ℤ => natSet (Encodable.encode z)) enc_rank).trans ((le_succ _).trans (le_succ _))
  · exact rank_pair_le _ _ _ (graph_rank_le _) (graph_rank_le _)

theorem usual_mem (a b : ℕ) : ZFSet.pair (natSet a) (natSet b) ∈ usual ((a : ℤ) - b) := by
  unfold usual
  rw [ZFSet.mem_range]
  exact ⟨⟨(a, b), rfl⟩, rfl⟩

theorem usual_inj : Function.Injective usual := by
  intro z w h
  have hm := usual_mem z.toNat (-z).toNat
  have hz : ((z.toNat : ℕ) : ℤ) - ((-z).toNat : ℕ) = z := by omega
  rw [hz, h] at hm
  unfold usual at hm
  obtain ⟨⟨p, hp⟩, he⟩ := ZFSet.mem_range.1 hm
  obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 he
  have e1 := natSet_inj h1
  have e2 := natSet_inj h2
  simp only at hp e1 e2
  rw [e1, e2] at hp
  rw [← hp]
  omega

theorem usual_rank (z : ℤ) : Ordinal.omega0 ≤ (usual z).rank := by
  rw [Ordinal.omega0_le]
  intro n
  have hm := usual_mem (n + z.toNat) (n + (-z).toNat)
  have hz : (((n + z.toNat : ℕ) : ℤ) - ((n + (-z).toNat : ℕ) : ℤ)) = z := by omega
  rw [hz] at hm
  have h1 := ZFSet.rank_lt_of_mem hm
  have h2 := rank_lt_pair_left (natSet (n + z.toNat)) (natSet (n + (-z).toNat))
  rw [natSet_rank] at h2
  have h3 : (n : Ordinal) ≤ ((n + z.toNat : ℕ) : Ordinal) := by
    exact_mod_cast (by omega : n ≤ n + z.toNat)
  exact (h3.trans ((le_succ _).trans h2.le)).trans h1.le

end OMA.B37621

open OMA.S_mo_37621 OMA.B37621 Order in
theorem OMA.solution : type_of% @OMA.S_mo_37621.main := by
  refine ⟨usual_inj, (fun z : ℤ => natSet (Encodable.encode z)), enc_inj, ?_⟩
  have hu := usual_rank 0
  have a1 := rank_lt_pair_left (usual 0) (usual 0)
  have a2 := rank_lt_pair_left (ZFSet.pair (usual 0) (usual 0)) (usual (0 + 0))
  have hmem : ZFSet.pair (ZFSet.pair (usual 0) (usual 0)) (usual (0 + 0)) ∈
      graph usual (· + ·) := ZFSet.mem_range.2 ⟨(0, 0), rfl⟩
  have a3 := ZFSet.rank_lt_of_mem hmem
  have a4 := rank_lt_pair_left (graph usual (· + ·)) (graph usual (· * ·))
  have a5 := rank_lt_pair_right (ZFSet.range usual)
    (ZFSet.pair (graph usual (· + ·)) (graph usual (· * ·)))
  have b1 : succ Ordinal.omega0 < (ZFSet.pair (usual 0) (usual 0)).rank :=
    lt_of_le_of_lt (succ_le_succ hu) a1
  have b2 : succ (succ (succ Ordinal.omega0)) <
      (ZFSet.pair (ZFSet.pair (usual 0) (usual 0)) (usual (0 + 0))).rank :=
    lt_of_le_of_lt (succ_le_succ (succ_le_of_lt b1)) a2
  have b3 := lt_trans b2 a3
  have b4 : succ (succ (succ (succ (succ Ordinal.omega0)))) <
      (ZFSet.pair (graph usual (· + ·)) (graph usual (· * ·))).rank :=
    lt_of_le_of_lt (succ_le_succ (succ_le_of_lt b3)) a4
  have b5 := lt_trans (lt_trans b4 (lt_succ _)) a5
  unfold record
  calc _ ≤ succ (succ (succ (succ Ordinal.omega0))) := record_enc_le
    _ < succ (succ (succ (succ (succ Ordinal.omega0)))) := lt_succ _
    _ < _ := b5
