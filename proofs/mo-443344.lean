import OMAStatements.S_mo_443344
import Mathlib

open OMA.S_mo_443344

theorem OMA.mo443344_xor_dist {n : ℕ} (a y : Word n) :
    hammingDist a (fun i => xor (a i) (y i)) = hammingDist (fun _ : Fin n => false) y := by
  unfold hammingDist
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases a i <;> cases y i <;> simp

theorem OMA.mo443344_ball_card {n : ℕ} (a : Word n) (t : ℕ) :
    (ball a t).card = (ball (fun _ : Fin n => false) t).card := by
  apply Finset.card_bij' (fun y _ => fun i => xor (a i) (y i)) (fun y _ => fun i => xor (a i) (y i))
  · intro y hy
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have := OMA.mo443344_xor_dist a (fun i => xor (a i) (y i))
    simp only [Bool.xor_self, Bool.false_xor, ← Bool.xor_assoc] at this
    rw [← this]; exact hy
  · intro y hy
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [OMA.mo443344_xor_dist]; exact hy
  · intro y _
    funext i; simp [← Bool.xor_assoc]
  · intro y _
    funext i; simp [← Bool.xor_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_443344.main := by
  intro N n γ hN hn hγ0 hγ1 hcard
  unfold tailProb
  have hempty : realGoodSamples N n γ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [realGoodSamples, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    set t := (Nat.ceil (γ * n) - 1) / 2 with ht
    have hpos : 0 < Nat.ceil (γ * (n : ℝ)) := by
      apply Nat.ceil_pos.mpr
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    have hdisj : (Set.univ : Set (Fin N)).PairwiseDisjoint (fun i => ball (x i) t) := by
      intro i _ j _ hij
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hyi hyj
      simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hyi hyj
      have h1 := hx i j hij
      have h2 : hammingDist (x i) (x j) ≤ hammingDist (x i) y + hammingDist y (x j) :=
        hammingDist_triangle _ _ _
      rw [hammingDist_comm y (x j)] at h2
      have h3 : Nat.ceil (γ * (n : ℝ)) ≤ hammingDist (x i) (x j) := Nat.ceil_le.mpr h1
      have h4 : 2 * t ≤ Nat.ceil (γ * (n : ℝ)) - 1 := Nat.mul_div_le _ _
      omega
    have hsum : (Finset.univ.biUnion (fun i => ball (x i) t)).card
        = ∑ i : Fin N, (ball (x i) t).card :=
      Finset.card_biUnion (fun i _ j _ hij => hdisj (Set.mem_univ i) (Set.mem_univ j) hij)
    have hle := Finset.card_le_univ (Finset.univ.biUnion (fun i => ball (x i) t))
    rw [hsum] at hle
    simp only [OMA.mo443344_ball_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hle
    omega
  rw [hempty]
  simp
