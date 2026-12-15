#!/usr/bin/env bash
# Re-run every machine check of this repository. Needs: elan (the toolchain is pinned by
# `lean-toolchain`) and python3. No network access beyond the toolchain download, no Mathlib.
#
#   scripts/check.sh                all checks
#   scripts/check.sh --quick        skip the from-scratch kernel replay
#   LAKE_SERIAL=1 scripts/check.sh  build Lean modules sequentially on memory-constrained hosts
set -euo pipefail
cd "$(dirname "$0")/.."

quick=0
[ "${1:-}" = "--quick" ] && quick=1

step() { printf '\n=== %s\n' "$*"; }
fail() { printf 'FAILED: %s\n' "$*" >&2; exit 1; }

step "1/6  lake build (Challenge, Solution, BarbaDyadic)"
if [ "${LAKE_SERIAL:-0}" = "1" ]; then
  for mod in \
    BarbaDyadic.CoreInit.NatArith \
    BarbaDyadic.CoreInit.IntDiffRing \
    BarbaDyadic.BarbaFrame.Finite \
    BarbaDyadic.BarbaFrame.Operators \
    BarbaDyadic.BarbaFrame.Parity \
    BarbaDyadic.BarbaFrame.Cross \
    BarbaDyadic.BarbaFrame.Degrees \
    BarbaDyadic.BarbaFrame.Bound \
    BarbaDyadic.BarbaFrame.Saturation \
    BarbaDyadic.BarbaFrame.Square \
    BarbaDyadic.BarbaFrame.Residual \
    BarbaDyadic.BarbaFrame.Rigidity \
    BarbaDyadic.BarbaFrame.Barba \
    BarbaDyadic.BarbaFrame.Uniqueness \
    BarbaDyadic.BarbaFrame.Equality \
    BarbaDyadic.BarbaFrame.Sylvester \
    BarbaDyadic.BarbaFrame.Dyadic \
    BarbaDyadic.BarbaFrame.Boundary \
    BarbaDyadic.BarbaFrame.Design \
    BarbaDyadic.BarbaFrame.Examples \
    BarbaDyadic.BarbaFrame.Results \
    BarbaDyadic.Defs \
    BarbaDyadic.Bridge \
    BarbaDyadic \
    Challenge \
    Solution; do
    lake build "$mod"
  done
else
  lake build
fi

step "2/6  source hygiene"
proofs=(
  Solution.lean
  BarbaDyadic.lean
  BarbaDyadic/Defs.lean
  BarbaDyadic/Bridge.lean
  BarbaDyadic/CoreInit/*.lean
  BarbaDyadic/BarbaFrame/*.lean
)
# Escape hatches must not occur in proof sources (mentions inside `backticks` are prose).
if grep -nE '(^|[^`A-Za-z_.])(sorry|native_decide|implemented_by|extern|ofReduceBool)([^`A-Za-z_]|$)' \
     "${proofs[@]}"; then
  fail "escape hatch found in proof sources"
fi
if grep -nE '^[[:space:]]*(private |protected |public )?(axiom|opaque|unsafe)[[:space:]]' \
     "${proofs[@]}" Challenge.lean; then
  fail "axiom / opaque / unsafe declaration found"
fi
if grep -nE '^[[:space:]]*set_option[[:space:]]' Challenge.lean Solution.lean; then
  fail "set_option is forbidden in Challenge.lean and Solution.lean"
fi
if grep -nE '^[[:space:]]*set_option[[:space:]]' "${proofs[@]}" \
     | grep -vE 'set_option[[:space:]]+(genInjectivity[[:space:]]+false|genSizeOf[[:space:]]+false|maxHeartbeats[[:space:]]+[0-9]+)[[:space:]]+in[[:space:]]*$'; then
  fail "disallowed or unscoped set_option found in proof sources"
fi
if grep -nE '^[[:space:]]*import ' Challenge.lean; then
  fail "Challenge.lean must not import anything (it is the self-contained specification)"
fi
# Every Lean source must begin with the `module` header (ordinary comments may precede it).
for f in Challenge.lean "${proofs[@]}"; do
  first=$(awk 'BEGIN { c = 0 }
    { if (c == 0 && $0 ~ /^\/-/) c = 1
      if (c == 1) { if ($0 ~ /-\/[[:space:]]*$/) c = 0; next }
      if ($0 ~ /^[[:space:]]*$/ || $0 ~ /^--/) next
      print; exit }' "$f")
  [ "$first" = "module" ] || fail "$f does not begin with the module header"
done
echo "hygiene passed across ${#proofs[@]} proof files + Challenge.lean; every Lean file is a module"

step "3/6  Challenge.lean review surface, Defs.lean identity, metadata alignment, and kernel Expr parity"
lines=$(wc -l < Challenge.lean | tr -d ' ')
bytes=$(wc -c < Challenge.lean | tr -d ' ')
[ "$lines" -le 300 ] || fail "Challenge.lean has $lines lines; review-surface target is <= 300"
[ "$bytes" -le 32768 ] || fail "Challenge.lean has $bytes bytes; review-surface target is <= 32 KiB"
n=$(grep -n '^end BarbaDyadic$' BarbaDyadic/Defs.lean | head -1 | cut -d: -f1)
[ -n "$n" ] || fail "cannot locate the end of the definitions in BarbaDyadic/Defs.lean"
n=$((n - 1))
cmp <(head -n "$n" BarbaDyadic/Defs.lean) <(head -n "$n" Challenge.lean) \
  || fail "the definition block of Challenge.lean differs from BarbaDyadic/Defs.lean"
if tail -n +"$((n + 1))" Challenge.lean \
     | grep -nE '^[[:space:]]*(def|abbrev|structure|class|instance|inductive|notation|macro|syntax|attribute)[[:space:]]'; then
  fail "Challenge.lean declares something other than theorems after the shared definitions"
fi
python3 -I -B - << 'PY'
import json, re, sys

cfg = json.load(open("comparator.json", encoding="utf-8"))
names = cfg["theorem_names"]
if not names:
    sys.exit("comparator.json theorem_names is empty")
prefix = "BarbaDyadic."
if not all(t.startswith(prefix) for t in names):
    sys.exit("All theorem_names must be in BarbaDyadic.*")
short = [t[len(prefix):] for t in names]

def lean_theorems(path):
    return re.findall(r"(?m)^theorem\s+([A-Za-z0-9_']+)", open(path, encoding="utf-8").read())

if lean_theorems("Challenge.lean") != short:
    sys.exit("Challenge.lean theorem list differs from comparator.json")
if lean_theorems("Solution.lean") != short:
    sys.exit("Solution.lean theorem list differs from comparator.json")

chal_text = open("Challenge.lean", encoding="utf-8").read()
sorry_count = len(re.findall(r":=\s*by\s+sorry\b", chal_text))
if sorry_count != len(short):
    sys.exit(f"Expected {len(short)} `:= by sorry` theorems in Challenge.lean, saw {sorry_count}")

yaml_text = open("formalization.yaml", encoding="utf-8").read()
decl_list = re.findall(r'^\s*-\s*declaration:\s*"(BarbaDyadic\.[^"]+)"', yaml_text, re.M)
lean_list = re.findall(r'^\s*lean:\s*"(BarbaDyadic\.[^"]+)"', yaml_text, re.M)
if decl_list != names:
    sys.exit("formalization.yaml main_results declarations differ from comparator.json")
if lean_list != names:
    sys.exit("formalization.yaml alignment.statements differ from comparator.json")
print(f"metadata alignment passed ({len(names)} theorems aligned across Challenge.lean, Solution.lean, comparator.json, formalization.yaml)")
PY

lake env lean --stdin << 'EOF'
import Lean

open Lean in
#eval show IO Unit from do
  initSearchPath (← findSysroot)
  let raw ← IO.FS.readFile "comparator.json"
  let json ← IO.ofExcept (Json.parse raw)
  let chalModName := (← IO.ofExcept (json.getObjValAs? String "challenge_module")).toName
  let solModName := (← IO.ofExcept (json.getObjValAs? String "solution_module")).toName
  let thmStrs ← IO.ofExcept (json.getObjValAs? (Array String) "theorem_names")
  if thmStrs.isEmpty then
    throw <| IO.userError "comparator.json has empty theorem_names"
  let chalEnv ← importModules #[{ module := chalModName }] {} (loadExts := false)
  let solEnv ← importModules #[{ module := solModName }] {} (loadExts := false)
  let mut queue : List Name := []
  for s in thmStrs do
    let nm := s.toName
    let some ciC := chalEnv.find? nm
      | throw <| IO.userError s!"Missing theorem {nm} in {chalModName}"
    let some ciS := solEnv.find? nm
      | throw <| IO.userError s!"Missing theorem {nm} in {solModName}"
    if ciC.levelParams != ciS.levelParams then
      throw <| IO.userError s!"levelParams mismatch on {nm}"
    if ciC.type != ciS.type then
      throw <| IO.userError s!"Kernel Expr type mismatch on {nm}"
    for u in ciC.type.getUsedConstants do
      if u.toString.startsWith "BarbaDyadic." then
        queue := u :: queue
  let mut visited : NameSet := {}
  let mut checkedDeps := 0
  while !queue.isEmpty do
    match queue with
    | [] => break
    | dep :: rest =>
      queue := rest
      if visited.contains dep then continue
      visited := visited.insert dep
      let some ciC := chalEnv.find? dep
        | throw <| IO.userError s!"Missing local dependency {dep} in {chalModName}"
      let some ciS := solEnv.find? dep
        | throw <| IO.userError s!"Missing local dependency {dep} in {solModName}"
      if ciC.levelParams != ciS.levelParams then
        throw <| IO.userError s!"levelParams mismatch on dependency {dep}"
      if ciC.type != ciS.type then
        throw <| IO.userError s!"Kernel Expr type mismatch on dependency {dep}"
      if ciC.value? != ciS.value? then
        throw <| IO.userError s!"Kernel Expr value mismatch on dependency {dep}"
      checkedDeps := checkedDeps + 1
      for u in ciC.type.getUsedConstants do
        if u.toString.startsWith "BarbaDyadic." && !visited.contains u then
          queue := u :: queue
      if let some v := ciC.value? then
        for u in v.getUsedConstants do
          if u.toString.startsWith "BarbaDyadic." && !visited.contains u then
            queue := u :: queue
  IO.println s!"Kernel Expr + levelParams parity passed ({thmStrs.size} theorems, {checkedDeps} transitive local definitions identical)"
EOF
echo "Challenge.lean: $lines lines, $bytes bytes; $n definition lines identical to Defs.lean"

step "4/6  full zero-axiom audit (all exported theorems + all local declarations)"
lake env lean --stdin << 'EOF'
import Solution
import BarbaDyadic
import Lean

open Lean in
#eval show MetaM Unit from do
  let raw ← IO.FS.readFile "comparator.json"
  let json ← IO.ofExcept (Json.parse raw)
  let thmStrs ← IO.ofExcept (json.getObjValAs? (Array String) "theorem_names")
  let permStrs ← IO.ofExcept (json.getObjValAs? (Array String) "permitted_axioms")
  let permSet : NameSet := permStrs.foldl (fun s a => s.insert a.toName) {}
  for s in thmStrs do
    let nm := s.toName
    let axs ← collectAxioms nm
    for a in axs do
      if !permSet.contains a then
        throwError s!"Disallowed axiom {a} on exported theorem {nm} (permitted: {permStrs})"
  let env ← getEnv
  let mut checkedLocal := 0
  let mut badLocal : List (Name × Array Name) := []
  for (nm, _) in env.constants.map₁.toList do
    let str := nm.toString
    if str.startsWith "BarbaDyadic." || str.startsWith "BarbaFrame." ||
       str.startsWith "CoreInit." || str.startsWith "BarbaDyadicBridge." then
      let axs ← collectAxioms nm
      checkedLocal := checkedLocal + 1
      if !axs.isEmpty then
        badLocal := (nm, axs) :: badLocal
  if !badLocal.isEmpty then
    for (nm, axs) in badLocal.take 20 do
      IO.println s!"  NON-EMPTY AXIOMS: {nm} -> {axs}"
    throwError s!"Found {badLocal.length} local declarations with non-empty axioms!"
  IO.println s!"Axiom audit passed ({thmStrs.size} exported theorems <= {permStrs}; {checkedLocal} local declarations across all modules have literal [] axioms)"
EOF

if [ "$quick" = 1 ]; then
  step "5/6  kernel replay skipped (--quick)"
else
  step "5/6  independent kernel replay of Solution and all its imports (leanchecker --fresh)"
  lake env leanchecker --fresh Solution
  echo "replayed"
fi

step "6/6  independent exact-arithmetic verification (python3, standard library only)"
python3 -I -B verification/verify.py
python3 -I -B verification/rigidity_tests.py

printf '\nAll checks passed.\n'
