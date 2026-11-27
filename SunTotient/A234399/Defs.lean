import SunTotient.Checker

/-!
# OEIS A234399

`a(n) = |{0 < k < n : 2^k * (2^φ(n-k) - 1) + 1 is prime}|`.

Zhi-Wei Sun conjectured (Dec 2013) that `a(n) > 0` for all `n > 1`.
Jason Yuen observed (OEIS comment, Nov 2024) that `a(5962) = 0`.  This directory contains a formal
proof of that fact.
-/

namespace SunTotient.A234399

/-- OEIS A234399: the number of `0 < k < n` such that `2^k * (2^φ(n-k) - 1) + 1` is prime. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Ioo 0 n).filter fun k => (2 ^ k * (2 ^ Nat.totient (n - k) - 1) + 1).Prime).card

/-- The index of the counterexample. -/
abbrev n₀ : ℕ := 5962

/-- A certificate item: `(k, factorisation of n₀ - k, compositeness certificate)`. -/
abbrev Item := ℕ × List (ℕ × ℕ) × Cert

/-- Boolean check of one item. -/
def checkItem (it : Item) : Bool :=
  factValid 1 it.2.1 && factProd it.2.1 == n₀ - it.1 &&
    it.2.2.check (2 ^ it.1 * (2 ^ factPhi it.2.1 - 1) + 1)

theorem checkItem_sound (it : Item) (h : checkItem it = true) :
    ¬ (2 ^ it.1 * (2 ^ Nat.totient (n₀ - it.1) - 1) + 1).Prime := by
  unfold checkItem at h
  rw [Bool.and_eq_true] at h
  rw [totient_eq_of_fact h.1]
  exact Cert.not_prime_of_check h.2

end SunTotient.A234399
