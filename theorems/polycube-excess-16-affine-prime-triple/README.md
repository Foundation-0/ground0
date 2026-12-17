<!-- SPDX-License-Identifier: Apache-2.0 -->
# Polycube Excess 16 Is the Affine Prime Triple $(6t+1,\,8t+1,\,12t+1)$

For a face-connected polycube of $n$ unit cubes write $m=6(\operatorname{vol}\operatorname{conv}P-n)$ for the sixfold hull excess. A recent manuscript (`mgpai22/math`, `math-sprint/results/missing-119`) shows that for $n\ge12$ the value $m=16$ is missing from the spectrum exactly when $(n+3)/2$, $(n+5)/4$ and $(n+4)/3$ are all prime, with $n=119$ first, which contradicts the first clause of Kurz's Conjecture 3 ([arXiv:2612.18485](https://arxiv.org/abs/2612.18485), Part II §II.6). Stripping the geometry away leaves one affine prime triple: **every missing $n$ is $24t-1$ with $6t+1$, $8t+1$, $12t+1$ prime and $t\not\equiv1\pmod 3$.** Whether infinitely many such $t$ exist is Dickson's conjecture for this triple, and nothing here proves it.

**Originating public study (open):** [`Foundation-0/math0#153`](https://github.com/Foundation-0/math0/pull/153) at [`bce2390a709191a20a8f7b8237fb700bd45999b2`](https://github.com/Foundation-0/math0/commit/bce2390a709191a20a8f7b8237fb700bd45999b2) ([`studies/polycube-excess-prime-triples/`](https://github.com/Foundation-0/math0/tree/bce2390a709191a20a8f7b8237fb700bd45999b2/studies/polycube-excess-prime-triples)).

**Status:** the reduction, local densities, singular-series enclosure, not-Carmichael residue and exact counts are **PROVED** (unconditional, exact); the Bateman–Horn prediction is **CONDITIONAL** and never gates a check; infinitude is **OPEN**. The geometric bridge and the Lean theorem `parameter_iff` are the manuscript's, cited and not re-proved or rebuilt here.

## Results

| Claim | Status |
|---|---|
| `Parameters(n)` $\Leftrightarrow\neg$`Exceptional(n)` for $n\ge12$ | Kernel-checked in the source manuscript; re-swept here literally over the five disjuncts on $[12,10^6]$: 0 mismatches, 279 exceptions, first $119$ and $839$ |
| Exceptional $n$ are exactly $24t-1$ with the three primes, $t\not\equiv1\pmod3$ | Proved (CRT and exact polynomial identities) |
| $\nu_2=0$, $\nu_3=1$, $\nu_p=3$ for $p\ge5$, so the triple is admissible; every $(at+1,bt+1,ct+1)$ is admissible | Proved; checked at all 9,592 primes below $10^5$ |
| $S=8\cdot\tfrac94\prod_{p\ge5}\frac{p^2(p-3)}{(p-1)^3}\in[11.432678904385404,\ 11.433021899615659]$ | Proved (exact rational partial product to $10^5$ plus a proved tail bound) |
| $(6t+1)(8t+1)(12t+1)$ is not Carmichael whenever $6t+1$ is prime, since $n-1=2t(288t^2+108t+13)$ and $Q=288t^2+108t+13\equiv1$ mod $3$ and mod $4$; Chernick's $(6,12,18)$ family is Carmichael whenever its factors are prime | Proved |
| 3,556 triples for $t\le10^6$ and 22,940 for $t\le10^7$; 49 / 279 / 1,767 / 11,234 missing $n$ up to $10^5/10^6/10^7/10^8$ | Exact sieve, two independent implementations |
| Rigorous bounds on $S\int_1^T dt/(\ln(6t+1)\ln(8t+1)\ln(12t+1))$ | Proved as bounds on a number (fixed-point integer Darboux sums) |
| Observed/predicted ratio 0.9953–0.9980 at $T=10^6$, 0.9989–1.0014 at $T=10^7$ | Conditional on Bateman–Horn; reported only |
| Infinitely many missing $n$ | Open (Dickson 1904; Bateman–Horn 1962) |

**N0** (input): the geometric classifier and `parameter_iff`, the first gap at $119$, the 49 exceptions below $10^5$, and the classical results of Korselt, Chernick, Dickson and Bateman–Horn. **N1** (here): the progression and mod-3 refinement, the densities and general admissibility, the certified singular series, the not-Carmichael residue, the counts to $10^7$ and the rigorous prediction bounds. Each is elementary; they are new to this archive and fully certified, not claimed new to the literature.

## Verification

Standard-library Python 3.11 or later. The main verifier runs 50 checks in about five seconds, every one through a counting `check()` so `-O` cannot silence it, and rewrites `POLYCUBE_PRIME_TRIPLES_CERT.json` deterministically. The extension sieves to $12\cdot10^7+1$ (about 250 MiB, a few seconds) and rewrites `POLYCUBE_PRIME_TRIPLES_1E7.json` the same way. `sha256sum -c` afterwards confirms both reproduced byte for byte.

```bash
cd theorems/polycube-excess-16-affine-prime-triple
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_polycube_prime_triples.py   # CHECKS 50, FAILURES 0, CERT_SHA256 861a953b...
done
python3 -I -B extend_counts_1e7.py
sha256sum -c SHA256SUMS
```

| Certificate | File SHA-256 |
|---|---|
| `POLYCUBE_PRIME_TRIPLES_CERT.json` | `0f67167a69dc94c0403602d1ed0a8965fe6f0bb56c1fdb6d44e9423775d2ab04` (printed payload `861a953b880406064273659ab28a059f8cd0c00deb085bc807e6eadd20199d11`) |
| `POLYCUBE_PRIME_TRIPLES_1E7.json` | `98027136e8356d214828f477198cf8ec0376cad6add7c63c4734ef27c238a05f` |

All four shipped files are byte-identical to the `math0` study head above.
