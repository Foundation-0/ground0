<!-- SPDX-License-Identifier: Apache-2.0 -->
# Fixed characters on a finite abelian kernel and the two Walsh ranks

Every parity on $C_4^2$ vanishes on $(2,2)$. Embed the same order-two group in $C_4\times C_2$ by sending its generator to $(2,1)$ and a single parity separates it. The embedding decides whether a bank of fixed characters can work at all.

**Originating public study (open)** [`Foundation-0/math0#158`](https://github.com/Foundation-0/math0/pull/158) at [`54d71b5f7493d391b95c7958d4ebaf12d2e8e6ed`](https://github.com/Foundation-0/math0/commit/54d71b5f7493d391b95c7958d4ebaf12d2e8e6ed) ([`studies/snf-separating-character-rank/`](https://github.com/Foundation-0/math0/tree/54d71b5f7493d391b95c7958d4ebaf12d2e8e6ed/studies/snf-separating-character-rank)). The arguments are in [`THEOREMS.md`](https://github.com/Foundation-0/math0/blob/54d71b5f7493d391b95c7958d4ebaf12d2e8e6ed/studies/snf-separating-character-rank/THEOREMS.md).

## Which observations suffice?

Let $\varphi:A\to B$ be a homomorphism of finite abelian groups, $K=\varphi^{-1}(nB)$ the kernel of the observed map modulo $nB$, and $H$ the common kernel of the target characters. For all targets killed by $m\mid n$, $H=mA$. Choose rows $A\to C_r$ once, before learning the target. The decoder may combine them with any character of $B/nB$ pulled back to $A$.

Such a bank exists exactly when $K\cap rA\subseteq H$. Indeed every available observation vanishes on this intersection. When the condition holds, the least number of rows is the number of nonunit Smith factors of $D=K/(K\cap H)$, equivalently $\max_p\dim_{\mathbb F_p}D/pD$. This includes the cap $r=n/m$ and arbitrary target families.

The same construction minimises the orders of the image factors simultaneously. Let $E_t$ be the image of $K\cap tA$ in $D$ and put

$$
b_i=\prod_p p^{\min\{h\ge0\,:\,\dim_{\mathbb F_p}(E_{p^h}/pE_{p^h})<i\}}.
$$

In descending divisibility order, factor $i$ of every working image is divisible by $b_i$, padding by ones. The integer presentation algorithm attains these orders without factoring. On $A=C_4$ with $K=2A$ and $H=0$, one row suffices at cap four, yet its image on $A$ needs all four values.

## Counting modes and counting bits

For a rational-valued function on a binary vector space let $S$ be its active Walsh labels. Walsh diagonalisation gives the translation matrix $(f(x+y))_{x,y}$ rational rank $\lvert S\rvert$. With linear side information of kernel $K$, the minimum number of extra parities is $w=\dim_{\mathbb F_2}\langle S|_K\rangle$ even with arbitrary decoding. The common annihilator of the restricted labels is the translation stabiliser in $K$, giving $2^w$ distinct translates. On three bits without side information, labels $\{1,2,3\}$ and $\{1,2,4\}$ both give rank three and require two and three bits respectively.

The proofs concern finite maps. They assume no arithmetic descent and construct no number field. The [binary certificate study](../rational-abc-cutoff-profile-smith-factors/README.md) also uses a Smith presentation but asks for a denominator.

## Verification

Standard-library Python 3.10 or later. The checker searches character spans independently of the Smith construction across 8,667 cases on 7,668 distinct maps, including 5,673 maps with a non-coordinate kernel in at least one case. It checks 340,020 targets, 654 blocked cases, 6,561 spectra on eight Walsh labels and 104,976 restricted translations, and rejects 15 mutations. The checker compares its own two-entry manifest byte for byte, so [replay/](replay/) keeps that manifest intact. The verifier and certificate are byte-identical to the pinned study.

```bash
cd theorems/snf-separating-character-rank
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags replay/verify_parity_snf.py
done
(cd replay && sha256sum -c SHA256SUMS)
sha256sum -c SHA256SUMS
```

| Certificate | SHA-256 |
|---|---|
| [`CERT.json`](replay/CERT.json) | `e42ecca8a288e281ac65dcc737edccc066c871113532be4036204218a32a26b3` |
