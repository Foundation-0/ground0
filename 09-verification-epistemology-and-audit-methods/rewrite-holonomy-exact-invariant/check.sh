#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
cd "$(dirname "$0")"
tmp=$(mktemp -d "$PWD/.check.XXXXXXXX")
trap 'python3 -I -B -c "import shutil,sys; shutil.rmtree(sys.argv[1])" "$tmp"' EXIT

verify=python/verify_rewrite_holonomy.py
python3 -I -B "$verify" > "$tmp/plain"
python3 -I -O -B "$verify" > "$tmp/optimized"
python3 -I -B -W error "$verify" > "$tmp/strict"
cmp "$tmp/plain" "$tmp/optimized"
cmp "$tmp/plain" "$tmp/strict"
cat "$tmp/plain"

compile() {
    "${CC:-cc}" -std=c11 -Wall -Wextra -Werror -pedantic "$@" src/rewrite_holonomy_cert.c
}
compile -O3 -o "$tmp/fast"
compile -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -no-pie -o "$tmp/safe"
for build in fast safe; do
    "$tmp/$build" > "$tmp/$build.json"
    cmp certificate.json "$tmp/$build.json"
done
"$tmp/fast" --bench

cp lean/{lean-toolchain,lakefile.toml,RewriteHolonomyCert.lean} "$tmp/"
(
    cd "$tmp"
    flock "${LEAN_BUILD_LOCK:-/tmp/lean_build.lock}" python3 -I -B - <<'PY'
import os
from pathlib import Path
import re
import sys

module = "RewriteHolonomyCert"
source = Path(module + ".lean").read_text()
names = re.findall(r"^theorem (\S+)", source, re.M)
if len(names) < 65 or names != re.findall(r"^#print axioms (\S+)", source, re.M):
    sys.exit("incomplete theorem inventory")


def run(program, *args):
    with open("output", "wb") as log:
        pid = os.posix_spawnp(program, [program, *args], os.environ,
                              file_actions=[(os.POSIX_SPAWN_DUP2, log.fileno(), 1)])
        _, status, usage = os.wait4(pid, 0)
    output = Path("output").read_text()
    print(f"{Path(program).name} peak RSS {usage.ru_maxrss} KiB")
    if status or usage.ru_maxrss >= 250*1024:
        sys.exit(output + "execution or resource check failed")
    return output


build = run("lake", "build")
checked = re.findall(r"'Holonomy\.([^']+)' does not depend on any axioms", build)
if checked != names or "depends on axioms:" in build:
    sys.exit(build + "unexpected proof dependencies")
os.environ["LEAN_PATH"] = ".lake/build/lib/lean"
run(str(Path.home() / ".local/bin/leanchecker"), "--fresh", module)
print(f"{len(names)} theorems with empty axiom sets")
PY
)
