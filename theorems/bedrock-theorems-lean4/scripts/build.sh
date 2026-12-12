#!/usr/bin/env bash
# Each target finishes before the next is scheduled, even from an empty cache.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
export LEAN_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""
lean --version
command -v leanchecker
measure() {
  python3 -I -B -c '
import resource, subprocess, sys
r = subprocess.run(sys.argv[1:], check=False)
rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
print(f"rc={r.returncode} peak_rss={rss} KiB", flush=True)
if rss >= 1536*1024:
    sys.exit("RSS limit exceeded")
sys.exit(r.returncode)
' "$@"
}
pool=(flock -w 900 /tmp/astra_lean_pool.lock env LEAN_NUM_THREADS=1)
for unit in Arithmetic Sums Determinant PowerArithmetic PrimePower FrameAlgebra \
    Overlap FrameBounds ParityBound Completion Restriction BarbaGram Tensor \
    Transpose HadamardBarba ThreeApexConsistency DividedDifferenceGap \
    LoewnerModeDetector CayleyMergeLaw Planar; do
  measure "${pool[@]}" lake build "BedrockTheorems.$unit"
done
measure "${pool[@]}" lake build
