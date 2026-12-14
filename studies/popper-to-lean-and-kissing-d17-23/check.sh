#!/usr/bin/env bash
set -euo pipefail

STUDY_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export PYTHONDONTWRITEBYTECODE=1

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "${TMP_DIR:?}"' EXIT

echo "==> 3-mode Python replay parity (python/verify_all.py)"
python3 -I -B "$STUDY_DIR/python/verify_all.py" > "$TMP_DIR/v1.json"
python3 -I -O -B "$STUDY_DIR/python/verify_all.py" > "$TMP_DIR/v2.json"
python3 -I -B -W error "$STUDY_DIR/python/verify_all.py" > "$TMP_DIR/v3.json"
cmp "$TMP_DIR/v1.json" "$TMP_DIR/v2.json"
cmp "$TMP_DIR/v1.json" "$TMP_DIR/v3.json"
cat "$TMP_DIR/v1.json"

echo "==> 3-mode Python mutation suite (tests/test_mutations.py)"
python3 -I -B "$STUDY_DIR/tests/test_mutations.py" > "$TMP_DIR/m1.json"
python3 -I -O -B "$STUDY_DIR/tests/test_mutations.py" > "$TMP_DIR/m2.json"
python3 -I -B -W error "$STUDY_DIR/tests/test_mutations.py" > "$TMP_DIR/m3.json"
cmp "$TMP_DIR/m1.json" "$TMP_DIR/m2.json"
cmp "$TMP_DIR/m1.json" "$TMP_DIR/m3.json"
grep -E '"verdict"|"mutations_' "$TMP_DIR/m1.json"

echo "==> Local SHA256SUMS"
(cd "$STUDY_DIR" && sha256sum -c SHA256SUMS > /dev/null)
echo "SHA256SUMS: OK"

if command -v lake >/dev/null 2>&1; then
  echo "==> Isolated Lean 4.36.0 build + VerifyAxioms + leanchecker --fresh"
  python3 -I -B "$STUDY_DIR/python/verify_all.py" --build
fi
