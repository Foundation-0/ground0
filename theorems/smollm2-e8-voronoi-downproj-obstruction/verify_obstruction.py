#!/usr/bin/env python3
"""Exact stdlib verifier for the SmolLM2-135M shifted-E8 Voronoi and down_proj obstruction."""

from fractions import Fraction as Q
from itertools import product
import json
import math
from pathlib import Path


HERE = Path(__file__).resolve().parent


def check(cond, msg):
    if not cond:
        raise ValueError(msg)


def verify_shifted_e8_codebook():
    orbits = []
    for u in product((1, 3, 5), repeat=8):
        t, f = u.count(3), u.count(5)
        if (f == 0 and (t <= 4 or t == 8)) or (f == 1 and t <= 1) or (f == 2 and t == 0):
            a = list(u)
            if sum(a) % 4:
                a[-1] *= -1
            orbits.append(tuple(2 * x for x in a))
    check(len(orbits) == 256, "shifted E8 orbit count")
    check(all(sum(v) % 8 == 0 for v in orbits), "table mod-8 parity")

    seen = set()
    for shift_bit in (0, 1):
        shift = 2 * shift_bit - 1
        for sign_lo in range(128):
            hi = (sign_lo.bit_count() ^ shift_bit) & 1
            signs = sign_lo | (hi << 7)
            for vec in orbits:
                pt = tuple(((-vec[j] if (signs >> j) & 1 else vec[j]) + shift) for j in range(8))
                check(all((c % 4) in (1, 3) for c in pt), "odd E8 coordinate residue")
                expected_mod = 3 if shift_bit == 1 else 1
                check(all((c % 4) == expected_mod for c in pt), "disjoint translate residue")
                seen.add(pt)
    check(len(seen) == 65536, "distinct 65,536 shifted E8 codewords")
    return len(seen)


def verify_byte_ledger(cert):
    arch = cert["architecture"]
    shapes = (
        (576, 576), (192, 576), (192, 576), (576, 576),
        (1536, 576), (1536, 576), (576, 1536),
    )
    total_w = arch["layers"] * sum(m * k for m, k in shapes)
    check(total_w == arch["linear_weights"] == 106168320, "total weights")
    total_rows = arch["layers"] * sum(m for m, _ in shapes)
    check(total_rows == arch["output_channels"] == 155520, "total rows")

    def shifted_bytes(group_mode):
        code_b = total_w // 4
        if group_mode == "half":
            scales = total_rows * 2
        else:
            scales = arch["layers"] * sum(m * (k // group_mode) for m, k in shapes)
        return code_b + 2 * scales

    streams = cert["streams"]
    check(shifted_bytes("half") == streams["p-half"]["linear_bytes"] == 27164160, "p-half linear bytes")
    check(shifted_bytes(64) == streams["p-tuned-64"]["linear_bytes"] == 29859840, "p64 linear bytes")
    check(shifted_bytes(32) == streams["p-small-32"]["linear_bytes"] == 33177600, "p32 linear bytes")
    check(Q(streams["p-half"]["linear_bytes"] * 8, total_w) == Q(131, 64), "2.046875 bpw")
    check(Q(streams["p-tuned-64"]["linear_bytes"] * 8, total_w) == Q(9, 4), "2.25 bpw")
    check(Q(streams["p-small-32"]["linear_bytes"] * 8, total_w) == Q(5, 2), "2.50 bpw")
    for row in streams.values():
        check(row["linear_bytes"] + arch["tied_embed_bytes"] == row["total_bytes"], "total bytes")


def verify_obstruction(cert):
    att = cert["attribution_validation"]
    budget_nats = math.log(att["target_ppl_wall"] / att["fp32_val_ppl"])
    check(att["down_delta_nll"] > budget_nats, "down_proj alone exceeds 55-PPL nat budget")
    check(math.isclose(att["down_ppl"], att["fp32_val_ppl"] * math.exp(att["down_delta_nll"]), rel_tol=1e-12),
          "down_proj PPL identity")

    ffn_kl = att["gate_kl"] + att["up_kl"] + att["down_kl"]
    check(0.798 < ffn_kl / att["proj_kl_sum"] < 0.799, "FFN share ~79.83%")
    check(math.isclose(att["proj_delta_nll_sum"] + att["proj_delta_nll_interaction"],
                       att["joint_nll_increase"], rel_tol=1e-12), "projection decomposition")
    check(math.isclose(att["band_delta_nll_sum"] + att["band_delta_nll_interaction"],
                       att["joint_nll_increase"], rel_tol=1e-12), "band decomposition")
    check(math.isclose(math.exp(att["proj_delta_nll_interaction"]),
                       att["proj_interaction_multiplier"], rel_tol=1e-12), "interaction multiplier")

    geo = cert["geometry_nearest_e15"]
    part_sum = geo["unbounded_e8_sse"] + geo["radius_clip_sse"] + geo["missing_orbit_sse"]
    check(math.isclose(part_sum, geo["nearest_e15_sse"], rel_tol=1e-12), "geometry SSE sum")
    voronoi_share = geo["unbounded_e8_sse"] / geo["nearest_e15_sse"]
    check(0.9120 < voronoi_share < 0.9121, "unbounded Voronoi >91.20% of nearest SSE")
    return {
        "codewords": 65536,
        "budget_nats": round(budget_nats, 6),
        "down_nats": round(att["down_delta_nll"], 6),
        "ffn_kl_pct": round(100.0 * ffn_kl / att["proj_kl_sum"], 2),
        "voronoi_sse_pct": round(100.0 * voronoi_share, 4),
    }


def main():
    cert = json.loads((HERE / "obstruction_certificate.json").read_text(encoding="utf-8"))
    n_codes = verify_shifted_e8_codebook()
    verify_byte_ledger(cert)
    summary = verify_obstruction(cert)
    check(n_codes == summary["codewords"], "codeword summary")
    print(json.dumps({"status": "PASS", **summary}, sort_keys=True))


if __name__ == "__main__":
    main()
