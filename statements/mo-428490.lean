import Mathlib

/-!
# Generalized primality test for Mersenne and Wagstaff numbers

Source: https://mathoverflow.net/questions/428490
Credit: @zarnab222-dev

The source sets N = (-a^p - 1)/(-a - 1) with a = 2 (Wagstaff numbers) or a = -2 (Mersenne numbers),
S_0 = 7, S_i = 2 T_|a|(S_(i-1)/2) with T_n the Chebyshev polynomial of the first kind, and observes:
N is prime if S_(p-1) = 2 T_m(3/2) (mod N), where m = |a| - (-|a|/a) - (-1)^((p - |a|/a)/2).
This states that implication for a = 2 and a = -2 and every odd p with 3 <= p <= 29.
Conventions: for |a| = 2 one has 2 T_2(x/2) = x^2 - 2, so S is the integer sequence S_0 = 7,
S_(i+1) = S_i^2 - 2. The numbers 2 T_n(3/2) are integers, given by U_0 = 2, U_1 = 3,
U_(n+2) = 3 U_(n+1) - U_n (the Chebyshev recurrence T_(n+2) = 2x T_(n+1) - T_n at x = 3/2, doubled).
All divisions in the formulas for N and m are exact for odd p, computed in the integers; the exponent
(p - |a|/a)/2 is a natural number; m is always 0, 2 or 4. Primality of N means primality of |N|.
-/

namespace OMA.S_mo_428490

/-- S_0 = 7, S_(i+1) = 2 T_2(S_i / 2) = S_i^2 - 2. -/
def S : ℕ → ℤ
  | 0 => 7
  | i + 1 => S i ^ 2 - 2

/-- U_n = 2 T_n(3/2). -/
def U : ℕ → ℤ
  | 0 => 2
  | 1 => 3
  | n + 2 => 3 * U (n + 1) - U n

/-- N = (-a^p - 1)/(-a - 1). -/
def N (a : ℤ) (p : ℕ) : ℤ := (-a ^ p - 1) / (-a - 1)

/-- m = |a| - (-|a|/a) - (-1)^((p - |a|/a)/2). -/
def m (a : ℤ) (p : ℕ) : ℤ := |a| - (-(|a| / a)) - (-1) ^ (((p : ℤ) - |a| / a) / 2).toNat

theorem main : ∀ a ∈ ({2, -2} : Finset ℤ), ∀ p : ℕ, 3 ≤ p → p ≤ 29 → Odd p →
    S (p - 1) ≡ U (m a p).toNat [ZMOD N a p] → (N a p).natAbs.Prime := by
  sorry

end OMA.S_mo_428490
