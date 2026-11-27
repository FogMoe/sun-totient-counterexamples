import Mathlib

/-!
# A kernel-evaluable compositeness checker

Every counterexample in this repository has the shape "for all `k` in a finite range, a certain
large number `N k` is not prime".  We prove such statements by reflection:

* `Cert` is a compositeness certificate: either a nontrivial divisor, or a Fermat witness, i.e. a
  base `a` with `a ^ (N - 1) % N ≠ 1`;
* `Cert.check N c : Bool` checks a certificate using only kernel-accelerated arithmetic on `ℕ`;
* `Cert.not_prime_of_check` is the soundness theorem.

Nothing here uses `native_decide`: certificates are evaluated with `decide +kernel`.
-/

namespace SunTotient

/-- `powModAux a m e i acc = acc ^ (2 ^ i) * a ^ (e % 2 ^ i) % m`: square-and-multiply, scanning the
lowest `i` bits of `e` from the top.  The `match` forces the accumulator to be evaluated at every
step, so that kernel evaluation does not build a tower of thunks. -/
def powModAux (a m e : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc % m
  | i + 1, acc =>
    match (if e.testBit i then acc * acc % m * a % m else acc * acc % m) with
    | 0 => 0
    | r + 1 => powModAux a m e i (r + 1)

/-- Modular exponentiation `a ^ e % m`, computed by square-and-multiply. -/
def powMod (a e m : ℕ) : ℕ := powModAux a m e (e.size) 1

theorem powModAux_eq (a m e : ℕ) : ∀ i acc : ℕ,
    powModAux a m e i acc = acc ^ (2 ^ i) * a ^ (e % 2 ^ i) % m
  | 0, acc => by simp [powModAux, Nat.mod_one]
  | i + 1, acc => by
    have key : ∀ r : ℕ, r = (if e.testBit i then acc * acc % m * a % m else acc * acc % m) →
        r ^ (2 ^ i) * a ^ (e % 2 ^ i) % m = acc ^ (2 ^ (i + 1)) * a ^ (e % 2 ^ (i + 1)) % m := by
      intro r hr
      have hmod : e % 2 ^ (i + 1) = 2 ^ i * (if e.testBit i then 1 else 0) + e % 2 ^ i := by
        rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq, Nat.add_comm]
        rcases Nat.mod_two_eq_zero_or_one (e / 2 ^ i) with h | h <;> simp [h]
      have hpow : acc ^ (2 ^ (i + 1)) = (acc * acc) ^ (2 ^ i) := by
        rw [pow_succ, pow_mul', ← sq]
      rw [hmod, hpow, hr]
      by_cases hb : e.testBit i
      · simp only [hb, if_true, mul_one, pow_add]
        have : (acc * acc % m * a % m) ^ 2 ^ i % m = ((acc * acc) ^ 2 ^ i * a ^ 2 ^ i) % m := by
          rw [← mul_pow, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, Nat.pow_mod (acc * acc % m * a),
            Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_mod]
        rw [Nat.mul_mod, this, ← Nat.mul_mod]
        ring_nf
      · simp only [hb, Bool.false_eq_true, if_false, mul_zero, zero_add]
        rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
    unfold powModAux
    split
    · next h =>
      have := key 0 h.symm
      rw [← this]
      have h2 : (2 : ℕ) ^ i ≠ 0 := by positivity
      simp [zero_pow h2]
    · next r h =>
      rw [powModAux_eq a m e i (r + 1)]
      exact key (r + 1) h.symm

theorem powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  unfold powMod
  rw [powModAux_eq, one_pow, one_mul, Nat.mod_eq_of_lt (Nat.lt_size_self e)]

/-- A compositeness certificate for a natural number. -/
inductive Cert where
  /-- A divisor `q` with `1 < q < N`. -/
  | factor (q : ℕ)
  /-- A base `a` with `0 < a < N` and `a ^ (N - 1) % N ≠ 1`. -/
  | fermat (a : ℕ)
  deriving Repr, DecidableEq

/-- Boolean check of a compositeness certificate. -/
def Cert.check (N : ℕ) : Cert → Bool
  | .factor q => decide (2 ≤ q) && decide (q < N) && decide (N % q = 0)
  | .fermat a => decide (0 < a) && decide (a < N) && !(powMod a (N - 1) N == 1)

/-- Soundness of the checker: a number with a valid certificate is not prime. -/
theorem Cert.not_prime_of_check {N : ℕ} {c : Cert} (h : c.check N = true) : ¬ N.Prime := by
  cases c with
  | factor q =>
    simp only [Cert.check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h2, hlt⟩, hdvd⟩ := h
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hdvd) h2 hlt
  | fermat a =>
    simp only [Cert.check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq] at h
    obtain ⟨⟨hpos, hlt⟩, hne⟩ := h
    intro hp
    apply hne
    have hcop : Nat.Coprime a N :=
      (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr
        (Nat.not_dvd_of_pos_of_lt hpos hlt)))
    have hfermat := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at hfermat
    rw [powMod_eq]
    have h1 : 1 % N = 1 := Nat.mod_eq_of_lt hp.one_lt
    simpa [Nat.ModEq, h1] using hfermat

/-! ## Certified totients

Evaluating `Nat.totient` by brute force is far too slow in the kernel, so totients are certified by
a prime factorisation: a list of pairs `(p, e)` with strictly increasing primes `p < 113 ^ 2`. -/

/-- The primes below `113`. -/
def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109]

/-- The product of all primes below `113`. -/
def smallPrimorial : ℕ := smallPrimes.prod

/-- A primality test for numbers below `113 ^ 2 = 12769`: either `p` is one of the primes below
`113`, or it has no prime factor below `113`. -/
def isPrimeSmall (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < 12769) && (smallPrimes.contains p || decide (Nat.gcd p smallPrimorial = 1))

theorem smallPrimes_prime : ∀ q ∈ smallPrimes, q.Prime := by
  intro q hq
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem dvd_smallPrimorial_of_prime_lt : ∀ q : ℕ, q < 113 → q.Prime → q ∣ smallPrimorial := by
  intro q hq hp
  interval_cases q <;> first | (decide +kernel) | (exact absurd hp (by norm_num))

theorem isPrimeSmall_sound {p : ℕ} (h : isPrimeSmall p = true) : p.Prime := by
  simp only [isPrimeSmall, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at h
  obtain ⟨⟨h2, hlt⟩, h | h⟩ := h
  · exact smallPrimes_prime p h
  · by_contra hnp
    have hpos : 0 < p := by omega
    have hmp : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
    have hsq : Nat.minFac p ^ 2 ≤ p := Nat.minFac_sq_le_self hpos hnp
    have hlt113 : Nat.minFac p < 113 := by
      by_contra hge
      have : 113 ^ 2 ≤ Nat.minFac p ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hdvd : Nat.minFac p ∣ Nat.gcd p smallPrimorial :=
      Nat.dvd_gcd (Nat.minFac_dvd p) (dvd_smallPrimorial_of_prime_lt _ hlt113 hmp)
    rw [h] at hdvd
    exact hmp.one_lt.ne' (Nat.dvd_one.mp hdvd)

/-- The number described by a factorisation. -/
def factProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: t => p ^ e * factProd t

/-- The totient of the number described by a factorisation. -/
def factPhi : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: t => p ^ (e - 1) * (p - 1) * factPhi t

/-- A factorisation is valid above `lb` if its primes are strictly increasing, all larger than `lb`,
pass `isPrimeSmall`, and have positive exponents. -/
def factValid : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | lb, (p, e) :: t => decide (lb < p) && decide (0 < e) && isPrimeSmall p && factValid p t

theorem lt_of_prime_dvd_factProd : ∀ (l : List (ℕ × ℕ)) (lb : ℕ), factValid lb l = true →
    ∀ q : ℕ, q.Prime → q ∣ factProd l → lb < q
  | [], _, _, q, hq, hdvd => by
    simp only [factProd, Nat.dvd_one] at hdvd
    exact absurd hdvd hq.one_lt.ne'
  | (p, e) :: t, lb, h, q, hq, hdvd => by
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hlb, _⟩, hp⟩, ht⟩ := h
    rcases (Nat.Prime.dvd_mul hq).mp hdvd with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq hq (isPrimeSmall_sound hp)).mp (hq.dvd_of_dvd_pow h1)
      omega
    · have := lt_of_prime_dvd_factProd t p ht q hq h1
      omega

theorem totient_factProd : ∀ (l : List (ℕ × ℕ)) (lb : ℕ), factValid lb l = true →
    Nat.totient (factProd l) = factPhi l
  | [], _, _ => by simp [factProd, factPhi]
  | (p, e) :: t, lb, h => by
    have h' := h
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨⟨_, he⟩, hp⟩, ht⟩ := h'
    have hpp : p.Prime := isPrimeSmall_sound hp
    have hcop : Nat.Coprime (p ^ e) (factProd t) := by
      apply Nat.Coprime.pow_left
      rw [Nat.Prime.coprime_iff_not_dvd hpp]
      intro hdvd
      have := lt_of_prime_dvd_factProd t p ht p hpp hdvd
      omega
    simp only [factProd, factPhi]
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hpp he, totient_factProd t p ht]

/-- A certified totient: if `f` is a valid factorisation of `m`, then `φ(m) = factPhi f`. -/
theorem totient_eq_of_fact {m : ℕ} {f : List (ℕ × ℕ)}
    (h : (factValid 1 f && factProd f == m) = true) : Nat.totient m = factPhi f := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.2]
  exact totient_factProd f 1 h.1

/-! ## Covering a range of indices by a list of checked items -/

/-- If every item of `l` passes the Boolean check `P`, the check `P` implies `Q` of the item's key,
and the keys of `l` are exactly `lo, lo + 1, …, lo + len - 1`, then `Q` holds on that range. -/
theorem forall_range_of_items {β : Type} (P : ℕ × β → Bool) (Q : ℕ → Prop)
    (hPQ : ∀ it : ℕ × β, P it = true → Q it.1) (l : List (ℕ × β)) (lo len : ℕ)
    (hall : l.all P = true) (hkeys : l.map Prod.fst = List.range' lo len) :
    ∀ k, lo ≤ k → k < lo + len → Q k := by
  intro k h1 h2
  have hk : k ∈ l.map Prod.fst := by
    rw [hkeys, List.mem_range'_1]
    exact ⟨h1, h2⟩
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hk
  exact hPQ it (List.all_eq_true.mp hall it hit)

end SunTotient
