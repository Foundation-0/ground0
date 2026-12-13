#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
source scripts/build.sh
echo 'Fresh replay'
measure "${pool[@]}" LEAN_PATH=.lake/build/lib/lean "$HOME/.local/bin/leanchecker" --fresh BedrockTheorems
tmp=$(mktemp -d)
trap 'rm -f "$tmp"/{first,second,third,optimized,strict}; rmdir "$tmp"' EXIT
for run in first second third; do
  python3 -I -B scripts/verify_all.py >"$tmp/$run"
done
python3 -I -O -B scripts/verify_all.py >"$tmp/optimized"
python3 -I -B -W error scripts/verify_all.py >"$tmp/strict"
for run in second third optimized strict; do
  cmp "$tmp/first" "$tmp/$run"
done
cat "$tmp/first"
printf 'Identical stdout SHA-256 '
sha256sum < "$tmp/first"
sha256sum -c SHA256SUMS
