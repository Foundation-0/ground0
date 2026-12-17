<!-- SPDX-License-Identifier: Apache-2.0 -->
# $T(8)=20$ for Trifferent Codes: An Independent Certificate by Joining Two Punctures

A ternary code is trifferent if every three distinct words take all three symbols together in some coordinate; $T(n)$ is the largest size at length $n$. **$T(8)=20$.** The certificate contains a twenty-word code, and the harder direction is an exhaustive exclusion of a twenty-first word in any code.

The value is known: Sascha Kurz, *Trifferent codes with small lengths*, [arXiv:2310.13563](https://arxiv.org/abs/2310.13563), determined $T(7)$, $T(8)$ and $T(9)$. What is offered here is an independent replay of the length-eight upper bound by a different search, plus a separate refinement of the fourth-moment estimate.

**Originating public study (open):** [`Foundation-0/math0#155`](https://github.com/Foundation-0/math0/pull/155) at [`aaa2660c4de1bb671efa5d14ac55ea16801a2b9c`](https://github.com/Foundation-0/math0/commit/aaa2660c4de1bb671efa5d14ac55ea16801a2b9c) ([`studies/trifference-t8-exact/`](https://github.com/Foundation-0/math0/tree/aaa2660c4de1bb671efa5d14ac55ea16801a2b9c/studies/trifference-t8-exact)). It closes the bracket $T(8)\in\{20,21\}$ left open in [`unit-charge-wells-and-disk-dimension-558`](../unit-charge-wells-and-disk-dimension-558/README.md), whose twenty-word example and projection argument it starts from.

**Status:** $T(8)=20$ is an **N0 known value** (Kurz) **with an independent exhaustive certificate**; the unpartitioned bound $F\le373/162+3(5/6)^n$ is **PROVED** (written argument, exact arithmetic checks) and is N1 relative to `math0#145`. No asymptotic rate is claimed.

## Why delete two classes

Deleting the seven words of one symbol in a balanced column leaves fourteen. Doing this in two columns gives two fourteen-word codes that must agree on their intersection; choosing the deleted classes to overlap in $r$ words makes the common part $7+r$ words in six coordinates. The search runs in reverse: start from the common part, build its two extensions, and ask which words could fill the last cell. The two extensions constrain one another before any last-cell word is placed.

| Search stage | Count |
|---|---:|
| Unbalanced splits with enough candidates | 487,024 |
| Balanced labelled tables (orbits) | 606 (25) |
| Balanced lift pairs | 427,624,275 |
| Last-cell searches | 295,503 |
| Completions to 21 words | **0** |

| Length | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Attained here | 3 | 4 | 6 | 9 | 10 | 13 | 16 | 20 | 27 |
| Upper bound replayed here | 3 | 4 | 6 | 9 | 10 | 13 | 16 | 20 | 30 |

At nine, $30$ follows by puncturing and Kurz's enumeration gives the matching $27$. No external classification enters the replay through length eight; the witness at eight is checked on all 1,140 of its triples.

## The fourth moment without partitioning

Resolving the repeated supports and triangles in the second distance shell of the pairs that a given pair permits gives

$$F\le\frac{373}{162}+3\Bigl(\frac56\Bigr)^n,$$

a gain of $7/162$ in the leading coefficient over the $190/81$ of `math0#145`. The partition estimate still has leading constant $2+o(1)$; the two statements are distinct.

## Verification

Python 3.10 or newer with a C++20 compiler available as `c++`, standard libraries only; no solver, downloaded table, installed package or network access. The single verifier embeds the integer search, compiles it in a temporary directory, runs six worker threads (about twelve seconds, peak child memory near 350 MiB), stops on any surviving extension, and prints the canonical certificate.

```bash
cd theorems/trifferent-codes-t8-equals-20
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_trifference_t8.py | cmp - TRIFFERENCE_T8_CERT.json
done
sha256sum -c SHA256SUMS
```

| Certificate | SHA-256 |
|---|---|
| `TRIFFERENCE_T8_CERT.json` | `34f8222bc589e30d09eb2ca74b985be5850f57a61c64b1147fa24d4886436bed` |
| `verify_trifference_t8.py` | `96855d4a0a0b63d7dd89b8a00542a23ef7df4f56cae88ea76d270e0c501aade6` |

Both shipped files are byte-identical to the `math0` study head above.
