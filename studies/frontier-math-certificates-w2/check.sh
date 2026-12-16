#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SRC_DIR="${SCRIPT_DIR}/src"
CERT_DIR="${SCRIPT_DIR}/certificates"
PY_DIR="${SCRIPT_DIR}/python"

BUILD_DIR="$(mktemp -d "${TMPDIR:-/tmp}/fmw2_check.XXXXXX")"
cleanup() {
    rm -rf "${BUILD_DIR}"
}
trap cleanup EXIT

echo "[1/5] Compiling C11 verifiers (-std=c11 -O2 -Wall -Wextra -Werror)..."
gcc -std=c11 -O2 -Wall -Wextra -Werror "${SRC_DIR}/kissing_exact_check_w2.c" -o "${BUILD_DIR}/kissing_opt"
gcc -std=c11 -O2 -Wall -Wextra -Werror "${SRC_DIR}/flip_graph_w2.c"         -o "${BUILD_DIR}/flip_opt"
gcc -std=c11 -O2 -Wall -Wextra -Werror "${SRC_DIR}/erdos_straus_10e10.c"    -o "${BUILD_DIR}/es_opt"

echo "[2/5] Compiling C11 verifiers under ASan + UBSan..."
gcc -std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror "${SRC_DIR}/kissing_exact_check_w2.c" -o "${BUILD_DIR}/kissing_san"
gcc -std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror "${SRC_DIR}/flip_graph_w2.c"         -o "${BUILD_DIR}/flip_san"
gcc -std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror "${SRC_DIR}/erdos_straus_10e10.c"    -o "${BUILD_DIR}/es_san"

echo "[3/5] Running exact C11 -O2 and ASan/UBSan checks..."
"${BUILD_DIR}/kissing_opt" --atlas "${CERT_DIR}/kissing_atlas_d3_24.json"
"${BUILD_DIR}/kissing_san" --atlas "${CERT_DIR}/kissing_atlas_d3_24.json"

"${BUILD_DIR}/flip_opt" --verify "${CERT_DIR}/bilinear_atlas_w2.json"
"${BUILD_DIR}/flip_san" --verify "${CERT_DIR}/bilinear_atlas_w2.json"

ES_10M="$("${BUILD_DIR}/es_opt" --limit 10000000)"
echo "${ES_10M}"
echo "${ES_10M}" | grep -q "total_primes=664579 "
echo "${ES_10M}" | grep -q "failures=0 "

ES_1M="$("${BUILD_DIR}/es_san" --limit 1000000)"
echo "${ES_1M}"
echo "${ES_1M}" | grep -q "total_primes=78498 "
echo "${ES_1M}" | grep -q "failures=0 "

# Verify all top-5 hardest 10^10 witnesses via exact C11 u256 arithmetic in both -O2 and ASan/UBSan
python3 -I -B - "${CERT_DIR}/erdos_straus_10e10_receipt.json" "${BUILD_DIR}/es_opt" "${BUILD_DIR}/es_san" << 'PY'
import json
import subprocess
import sys

receipt = json.loads(open(sys.argv[1], encoding="utf-8").read())
bins = sys.argv[2:4]
for row in receipt["top5_hardest_primes"]:
    args = [str(row["p"]), str(row["x"]), str(row["y"]), str(row["z"])]
    for b in bins:
        res = subprocess.run([b, "--verify-quad", *args], check=False, capture_output=True, text=True)
        if res.returncode != 0 or "status=PASS" not in res.stdout:
            raise SystemExit(f"FAIL {b} --verify-quad {args}: {res.stdout} {res.stderr}")
print("ERDOS_STRAUS_TOP5_C11_U256_PARITY: checked=5x2 status=PASS")
PY

echo "[4/5] Running 3-mode isolated Python exact verifier (-I -B, -I -O -B, -I -B -W error)..."
python3 -I -B         "${PY_DIR}/verify_frontier_w2.py" > "${BUILD_DIR}/py_a.json"
python3 -I -O -B      "${PY_DIR}/verify_frontier_w2.py" > "${BUILD_DIR}/py_b.json"
python3 -I -B -W error "${PY_DIR}/verify_frontier_w2.py" > "${BUILD_DIR}/py_c.json"
cmp "${BUILD_DIR}/py_a.json" "${BUILD_DIR}/py_b.json"
cmp "${BUILD_DIR}/py_a.json" "${BUILD_DIR}/py_c.json"
cat "${BUILD_DIR}/py_a.json"

echo "[5/5] Running 3-mode isolated adversarial mutation suite..."
python3 -I -B         "${PY_DIR}/mutation_suite_w2.py" > "${BUILD_DIR}/mut_a.json"
python3 -I -O -B      "${PY_DIR}/mutation_suite_w2.py" > "${BUILD_DIR}/mut_b.json"
python3 -I -B -W error "${PY_DIR}/mutation_suite_w2.py" > "${BUILD_DIR}/mut_c.json"
cmp "${BUILD_DIR}/mut_a.json" "${BUILD_DIR}/mut_b.json"
cmp "${BUILD_DIR}/mut_a.json" "${BUILD_DIR}/mut_c.json"
cat "${BUILD_DIR}/mut_a.json"

echo "ALL_FRONTIER_MATH_W2_CHECKS: PASS"
