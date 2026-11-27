import SunTotient.A234399.Chunk00
import SunTotient.A234399.Chunk01
import SunTotient.A234399.Chunk02
import SunTotient.A234399.Chunk03
import SunTotient.A234399.Chunk04
import SunTotient.A234399.Chunk05
import SunTotient.A234399.Chunk06
import SunTotient.A234399.Chunk07
import SunTotient.A234399.Chunk08
import SunTotient.A234399.Chunk09
import SunTotient.A234399.Chunk10
import SunTotient.A234399.Chunk11

/-!
# OEIS A234399: `a(5962) = 0`

Assembles the certificate chunks into the statement that Sun's conjecture `a(n) > 0` for all
`n > 1` fails at `n = 5962` (first observed by Jason Yuen, OEIS, Nov 2024).
-/

namespace SunTotient.A234399

/-- For every `0 < k < 5962`, the number `2^k * (2^φ(5962-k) - 1) + 1` is composite. -/
theorem not_prime (k : ℕ) (h1 : 0 < k) (h2 : k < 5962) :
    ¬ (2 ^ k * (2 ^ Nat.totient (5962 - k) - 1) + 1).Prime := by
  have cover := forall_range_of_items checkItem
    (fun k => ¬ (2 ^ k * (2 ^ Nat.totient (n₀ - k) - 1) + 1).Prime) checkItem_sound
  rcases Nat.lt_or_ge k 501 with h | h
  · exact cover items00 1 500 items00_ok items00_keys k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1001 with h | h
  · exact cover items01 501 500 items01_ok items01_keys k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1501 with h | h
  · exact cover items02 1001 500 items02_ok items02_keys k (by omega) (by omega)
  rcases Nat.lt_or_ge k 2001 with h | h
  · exact cover items03 1501 500 items03_ok items03_keys k (by omega) (by omega)
  rcases Nat.lt_or_ge k 2501 with h | h
  · exact cover items04 2001 500 items04_ok items04_keys k (by omega) (by omega)
  rcases Nat.lt_or_ge k 3001 with h | h
  · exact cover items05 2501 500 items05_ok items05_keys k (by omega) (by omega)
  rcases Nat.lt_or_ge k 3501 with h | h
  · exact cover items06 3001 500 items06_ok items06_keys k (by omega) (by omega)
  rcases Nat.lt_or_ge k 4001 with h | h
  · exact cover items07 3501 500 items07_ok items07_keys k (by omega) (by omega)
  rcases Nat.lt_or_ge k 4501 with h | h
  · exact cover items08 4001 500 items08_ok items08_keys k (by omega) (by omega)
  rcases Nat.lt_or_ge k 5001 with h | h
  · exact cover items09 4501 500 items09_ok items09_keys k (by omega) (by omega)
  rcases Nat.lt_or_ge k 5501 with h | h
  · exact cover items10 5001 500 items10_ok items10_keys k (by omega) (by omega)
  exact cover items11 5501 461 items11_ok items11_keys k (by omega) (by omega)

/-- `a(5962) = 0`: no `0 < k < 5962` makes `2^k * (2^φ(5962-k) - 1) + 1` prime. -/
theorem a_5962 : a 5962 = 0 := by
  unfold a
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk
  rw [Finset.mem_Ioo] at hk
  exact not_prime k hk.1 hk.2

/-- Sun's conjecture that `a(n) > 0` for all `n > 1` is false. -/
theorem conjecture_false : ¬ ∀ n : ℕ, 1 < n → 0 < a n := by
  intro h
  have h5962 := h 5962 (by norm_num)
  rw [a_5962] at h5962
  exact lt_irrefl 0 h5962

end SunTotient.A234399
