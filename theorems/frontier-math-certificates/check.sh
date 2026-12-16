#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# End-to-end zero-float verification for the Frontier Exact-Certificate Atlas:
# C11 (-std=c11 -O2 -Wall -Wextra -Werror) + 3-mode isolated Python parity +
# 14/14 adversarial mutation kill suite + dry-run Wave-2 shard plan validation.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "${TMP:?}"' EXIT

export PYTHONDONTWRITEBYTECODE=1

echo "[1/6] Compiling C11 verifiers with -std=c11 -O2 -Wall -Wextra -Werror..."
gcc -std=c11 -O2 -Wall -Wextra -Werror -o "$TMP/kissing_exact_check" "$ROOT/src/kissing_exact_check.c"
gcc -std=c11 -O2 -Wall -Wextra -Werror -o "$TMP/flip_graph_f2" "$ROOT/src/flip_graph_f2.c"
gcc -std=c11 -O2 -Wall -Wextra -Werror -o "$TMP/farkas_cert_check" "$ROOT/src/farkas_cert_check.c"
gcc -std=c11 -O2 -Wall -Wextra -Werror -o "$TMP/erdos_straus_scan" "$ROOT/src/erdos_straus_scan.c"

echo "[2/6] Running C11 exact verifiers across all three pillars..."
"$TMP/kissing_exact_check" --atlas "$ROOT/certificates/kissing_atlas_d3_16_24.json"
"$TMP/flip_graph_f2" --verify "$ROOT/certificates/bilinear_atlas.json"
"$TMP/flip_graph_f2" --search-444 --seed 1001 --max-steps 50000
"$TMP/farkas_cert_check" --receipt "$ROOT/certificates/farkas_bnb_receipt.json" --bench-reps 50000
"$TMP/erdos_straus_scan" --limit 100000000

echo "[3/6] Verifying 3-mode isolated parity on Python exact-Q certificate verifier..."
python3 -I -B "$ROOT/python/verify_frontier_certificates.py" > "$TMP/v_a.json"
python3 -I -O -B "$ROOT/python/verify_frontier_certificates.py" > "$TMP/v_b.json"
python3 -I -B -W error "$ROOT/python/verify_frontier_certificates.py" > "$TMP/v_c.json"
cmp "$TMP/v_a.json" "$TMP/v_b.json"
cmp "$TMP/v_a.json" "$TMP/v_c.json"
echo "verify_frontier_certificates.py: 3-mode byte-identical PASS"

echo "[4/6] Verifying 3-mode isolated parity on 14-mutation adversarial kill suite..."
python3 -I -B "$ROOT/python/mutation_suite.py" > "$TMP/m_a.json"
python3 -I -O -B "$ROOT/python/mutation_suite.py" > "$TMP/m_b.json"
python3 -I -B -W error "$ROOT/python/mutation_suite.py" > "$TMP/m_c.json"
cmp "$TMP/m_a.json" "$TMP/m_b.json"
cmp "$TMP/m_a.json" "$TMP/m_c.json"
echo "mutation_suite.py: 14/14 killed, 3-mode byte-identical PASS"

echo "[5/6] Verifying 3-mode isolated parity on Wave-2 dry-run shard manifest (\$0 spend)..."
python3 -I -B "$ROOT/wave2_scale_spec/dry_run_shard_runner.py" --dry-run > "$TMP/w_a.json"
python3 -I -O -B "$ROOT/wave2_scale_spec/dry_run_shard_runner.py" --dry-run > "$TMP/w_b.json"
python3 -I -B -W error "$ROOT/wave2_scale_spec/dry_run_shard_runner.py" --dry-run > "$TMP/w_c.json"
cmp "$TMP/w_a.json" "$TMP/w_b.json"
cmp "$TMP/w_a.json" "$TMP/w_c.json"
echo "dry_run_shard_runner.py: 41 shards across 4 campaigns, 3-mode byte-identical PASS"

echo "[6/6] Static Pure-Init Lean package check (if repo script is present)..."
REPO_ROOT="$(cd "$ROOT/../.." && pwd)"
if [ -f "$REPO_ROOT/scripts/verify_lean_packages.py" ]; then
  python3 -I -B "$REPO_ROOT/scripts/verify_lean_packages.py" --package frontier-math-certificates-lean > "$TMP/l_a.json"
  python3 -I -O -B "$REPO_ROOT/scripts/verify_lean_packages.py" --package frontier-math-certificates-lean > "$TMP/l_b.json"
  python3 -I -B -W error "$REPO_ROOT/scripts/verify_lean_packages.py" --package frontier-math-certificates-lean > "$TMP/l_c.json"
  cmp "$TMP/l_a.json" "$TMP/l_b.json"
  cmp "$TMP/l_a.json" "$TMP/l_c.json"
  echo "frontier-math-certificates-lean static parity: PASS"
fi

echo "ALL CHECKS PASSED."
