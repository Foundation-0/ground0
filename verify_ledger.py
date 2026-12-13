#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the provenance ledger and the canonical static Lean package inventory."""

import contextlib
import io
import json
import runpy
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def main() -> int:
    if len(sys.argv) != 1:
        print("usage: python3 -I -B verify_ledger.py", file=sys.stderr)
        return 2

    scripts = ROOT / "scripts"
    if runpy.run_path(str(scripts / "verify_ground0.py"))["main"]():
        return 1

    report = io.StringIO()
    with contextlib.redirect_stdout(report):
        status = runpy.run_path(str(scripts / "verify_lean_packages.py"))["main"]()
    if status:
        return status

    expected = report.getvalue()
    if (ROOT / "ledger.json").read_bytes() != expected.encode("utf-8"):
        print("FAIL ledger.json differs from the static Lean package report", file=sys.stderr)
        return 1

    inventory = json.loads(expected)
    print("hosted packages:", inventory["packages_checked"])
    print("public theorems:", inventory["public_theorems"])
    print("empty axiom sets:", inventory["axiom_breakdown"]["zero_axioms"])
    print("Ledger and package inventory PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
