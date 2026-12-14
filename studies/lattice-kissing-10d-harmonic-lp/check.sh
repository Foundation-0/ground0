#!/usr/bin/env bash
set -euo pipefail

STUDY_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export PYTHONDONTWRITEBYTECODE=1
export CUDA_VISIBLE_DEVICES=""

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "${TMP_DIR:?}"' EXIT

echo "==> [1/4] 3-mode R4 parity: python/verify_all.py"
python3 -I -B "$STUDY_DIR/python/verify_all.py" --json > "$TMP_DIR/v1.json"
python3 -I -O -B "$STUDY_DIR/python/verify_all.py" --json > "$TMP_DIR/v2.json"
python3 -I -B -W error "$STUDY_DIR/python/verify_all.py" --json > "$TMP_DIR/v3.json"
cmp "$TMP_DIR/v1.json" "$TMP_DIR/v2.json"
cmp "$TMP_DIR/v1.json" "$TMP_DIR/v3.json"
python3 -I -B "$STUDY_DIR/python/verify_all.py"

echo "==> [2/4] 3-mode R4 parity: tests/test_mutations.py"
python3 -I -B "$STUDY_DIR/tests/test_mutations.py" > "$TMP_DIR/m1.txt"
python3 -I -O -B "$STUDY_DIR/tests/test_mutations.py" > "$TMP_DIR/m2.txt"
python3 -I -B -W error "$STUDY_DIR/tests/test_mutations.py" > "$TMP_DIR/m3.txt"
cmp "$TMP_DIR/m1.txt" "$TMP_DIR/m2.txt"
cmp "$TMP_DIR/m1.txt" "$TMP_DIR/m3.txt"
cat "$TMP_DIR/m1.txt"

echo "==> [3/4] Local SHA256SUMS"
(cd "$STUDY_DIR" && sha256sum -c SHA256SUMS > /dev/null)
echo "SHA256SUMS: OK"

if [[ "${1:-}" != "--skip-build" ]] && command -v lake >/dev/null 2>&1; then
  echo "==> [4/4] Isolated Lean 4.36.0 build, axiom manifest match, and leanchecker --fresh"
  python3 -I -B "$STUDY_DIR/python/verify_all.py" --build
else
  echo "==> [4/4] Skipping live Lean rebuild"
fi

echo "ALL CHECKS PASSED"
