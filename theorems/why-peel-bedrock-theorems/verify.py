"""Run four exact certificates and require a specific rejection per source mutation."""

import ast
import contextlib
import io
import os
from pathlib import Path
import resource
import sys

ROOT = Path(__file__).resolve().parent
MODULES = ("prediction_a", "prediction_diff", "prediction_gram", "prediction_e")
os.environ["CUDA_VISIBLE_DEVICES"] = ""


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def load(source, name):
    tree = ast.parse(source, filename=name)
    for node in ast.walk(tree):
        require(not isinstance(node, ast.Assert), f"{name} bare assertion")
        if isinstance(node, ast.Constant):
            require(type(node.value) not in (float, complex), f"{name} inexact literal")
    namespace = {"__name__": name}
    exec(compile(tree, name, "exec"), namespace)
    return namespace


def verify(name):
    source = (ROOT / (name + ".py")).read_text(encoding="utf-8")
    module = load(source, name)
    module["run"]()
    prefix, tail = source.split("\nMUTATIONS =")
    mutations = module["MUTATIONS"]
    require(len(mutations) >= 6, f"{name} too few controls")
    seen = set()
    for i, (old, new, expected) in enumerate(mutations, 1):
        tag = f"{name} #{i}"
        require(old != new and prefix.count(old) == 1, f"{tag} ambiguous site {old!r}")
        changed = prefix.replace(old, new, 1)
        require(changed not in seen, f"{tag} duplicate mutation")
        seen.add(changed)
        mutant = load(changed + "\nMUTATIONS =" + tail, tag)
        # Syntax errors, unrelated exceptions and unexpected labels never count.
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                mutant["run"]()
        except ValueError as exc:
            require(type(exc) is ValueError and exc.args == (expected,),
                    f"{tag} unexpected rejection {exc!r}, expected {expected!r}")
        else:
            raise RuntimeError(f"{tag} survived {old!r} -> {new!r}")
    print(f"Mutation suite {name} killed={len(seen)}/{len(mutations)}")
    return len(seen)


def main():
    self_tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    require(not any(isinstance(n, ast.Assert) for n in ast.walk(self_tree)), "verifier assertion")
    count = sum(verify(name) for name in MODULES)
    require(count >= 25, "mutation budget")
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    require(rss < 250 * 1024, "RSS limit")
    if "--rss" in sys.argv[1:]:
        print(f"peak RSS {rss} KiB", file=sys.stderr)
    print(f"PASS exact CPU checks | mutants {count}/{count} | bare assertions=0")


if __name__ == "__main__":
    main()
