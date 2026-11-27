# Sun's totient-exponent prime conjectures: a counterexample search

A record of a computational search for counterexamples to a family of conjectures that
Zhi-Wei Sun posted to the OEIS in December 2013, together with a small Lean 4 toolkit for turning
such counterexamples into kernel-checked proofs.

**This repository contains no new mathematical result.** The search found two counterexamples
independently, and both had already been published by someone else a few hours earlier:

| Conjecture | Counterexample | First published by |
|---|---|---|
| [A234360](https://oeis.org/A234360), fourth assertion: for `n > 3` some `0 < k < n` makes `k(k+1)^(φ(n-k)/2) - 1` prime | `n = 3998` | [DevSingh05/oeis-a234360](https://github.com/DevSingh05/oeis-a234360) |
| [A234388](https://oeis.org/A234388) (ii): every `n > 2` is `k + m` with `2^k (2^φ(m) - 1) - 1` prime | `n = 9144` | [DevSingh05/oeis-a234388](https://github.com/DevSingh05/oeis-a234388) |
| [A234388](https://oeis.org/A234388) (i) / [A234399](https://oeis.org/A234399): the same with `+ 1` | `n = 5962` | Jason Yuen, OEIS comment, Nov 2024 |

Credit for those results belongs to the people in the last column. What is here is the method,
the search code, and how far the remaining conjectures were checked.

## Why these conjectures should fail

Each conjecture says: for every `n` there is a `k < n` such that some number with `φ(n-k)` (or
`φ(k)`) in an exponent is prime. Those numbers have on the order of `n` bits, so each is prime with
probability about `c/n`, and there are only about `n` candidates. The expected number of prime
witnesses therefore does not grow with `n`: sampled near `n = 1250` it was between 8 and 27,
depending on the variant. A conjecture like that is expected to fail at some `n`; the only question
is how far one has to compute.

## How far each variant was checked

"No counterexample below" means that for every smaller `n` a witness passing GMP's probable-prime
test was found. That is a computation, not a proof. The two counterexamples in `search/hits.txt`
are different: there every candidate was shown composite.

| Sequence | Variant (key in `search/search.py`) | No counterexample below |
|---|---|---|
| A234309 (i) | `309i`: `2^φ(k) + 2^φ(n-k) - 1`, `2 < k ≤ n/2` | 9540 |
| A234309 (ii) | `309iia`: `2^k + 2^φ(n-k) - 1` | 9520 |
| A234309 (ii) | `309iib`: `2^σ(j) + 2^φ(n-j) - 1` | 9880 |
| A234337, A234347 | `337_3`: `3^k + 3^(φ(n-k)/2) - 1` | 9520 |
| A234337 | `337_4`: `4^k + 4^(φ(n-k)/2) - 1` | 9500 |
| A234337 | `337_2`: `2^k + 2^(φ(n-k)/2) - 1` | 7160 |
| A234359 | `359_5` … `359_8`: `a^φ(k) + a^(φ(n-k)/2) - 1`, `a = 5, 6, 7, 8` | 9860, 9840, 9820, 9800 |
| A234359 | `359_2`, `359_3`, `359_4`: the same with `a = 2, 3, 4` | 7160, 7140, 7140 |
| A234344 | `344`: `2^(φ(k)/2) + 3^(φ(n-k)/2)` | 7160 |
| A234361 | `361`: `2^(φ(k)/2) · 3^(φ(n-k)/4) + 1` | 7140 |
| A234388 (ii) | `388ii` | fails at 9144, none smaller |
| A234388 (i) | `388i` | fails at 5962, none smaller |

The search was stopped at this point on purpose.

## Lean toolkit

`SunTotient/Checker.lean` is a compositeness checker that the Lean kernel can evaluate:

- a certificate is a nontrivial divisor or a Fermat witness (`a ^ (N - 1) % N ≠ 1`);
- totients are certified by a prime factorisation, because evaluating `Nat.totient` by brute force
  is far too slow in the kernel (it manages roughly 5000 recursion steps per second);
- certificates are checked with `decide +kernel`; there is no `native_decide`, and the soundness
  theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

Status of the Lean code, stated plainly:

| File | Status |
|---|---|
| `SunTotient/Checker.lean` | builds |
| `SunTotient/A234399/Defs.lean` | builds |
| `SunTotient/A234399/Chunk00.lean` (`1 ≤ k ≤ 500` for `n = 5962`) | builds, about 2 minutes |
| `SunTotient/A234399/Chunk01.lean` … `Chunk11.lean` | generated, **not yet built** |
| `SunTotient/A234399/Main.lean` (the theorem `a 5962 = 0`) | written, **not yet built** |

So the `A234399` directory is an unfinished formalisation of Jason Yuen's counterexample, and a
finished one already exists in DevSingh05's repository. Each 500-item chunk needs more than 6 GB of
memory to check, so build them one at a time, or regenerate with a smaller `CHUNK` in
`scripts/gen_certs.py`. The default `lake build` target only builds the checker.

## Reproducing

```bash
pip install gmpy2 sympy
python search/search.py 12000 2500 388ii,337_4     # N_max, N_min, variants; resumes from sunfam_done.txt
python scripts/gen_certs.py A234399 5962           # writes SunTotient/A234399/Chunk*.lean
lake exe cache get && lake build                   # Lean 4.33.1, mathlib v4.33.1
```

## AI usage

The search, the certificates and the Lean code were written with Claude (Anthropic) as an
assistant.
