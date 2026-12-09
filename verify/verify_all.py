#!/usr/bin/env python3
"""Recompute each certificate and atomically write a deterministic JSON summary."""

import json
import os
from importlib import import_module
from pathlib import Path
import sys
from tempfile import NamedTemporaryFile

MODULES = (
    "four_factor_facets",
    "four_factor_cones",
    "four_factor_blocks",
    "high_dim_bounds",
    "five_factor_lower",
    "five_factor_upper",
    "finite_cases",
    "verify_v120_upgrades",
)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit -O and PYTHONOPTIMIZE).")
    sys.dont_write_bytecode = True
    os.environ["OMP_NUM_THREADS"] = "1"
    results = {}
    for name in MODULES:
        results[name] = import_module(name).run()
        print(name.replace("_", " ") + " passed", flush=True)
    target = Path(__file__).resolve().with_name("verification_summary.json")
    temporary = None
    try:
        with NamedTemporaryFile(
            "w", dir=target.parent, delete=False, encoding="utf-8"
        ) as out:
            temporary = Path(out.name)
            json.dump(results, out, indent=2, sort_keys=True)
            out.write("\n")
        temporary.chmod(0o644)
        temporary.replace(target)
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)
    print("All certificates passed.")


if __name__ == "__main__":
    main()
