#!/usr/bin/env python3
"""Compare locally built proof exports and replay one kernel at a time.

Unsandboxed verification of a trusted build. This does not verify
source isolation or correspondence to a clean checkout.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import time

os.chdir(Path(__file__).resolve().parents[1])
os.environ.pop("ELAN_TOOLCHAIN", None)
os.environ.update(LEAN_NUM_THREADS="1", MATHLIB_NO_CACHE_ON_UPDATE="1")
os.nice(12)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("output", type=Path, help="new directory for exports and logs")
parser.add_argument("--config", type=Path, default=Path("comparator.json"))
parser.add_argument("--only", nargs="+", help="run the specified checkers or 'compare'")
parser.add_argument("--reuse-exports", action="store_true")
args = parser.parse_args()
out = args.output.resolve()
out.mkdir(exist_ok=args.reuse_exports, parents=True)
os.environ["TMPDIR"] = str(out)
config = json.loads(args.config.read_text())
version = sp.check_output(["lean", "--version"], text=True).strip()
revision = sp.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
print(revision, version, flush=True)
bin_dir = Path(sp.check_output(["elan", "which", "lean"], text=True).strip()).parent
# Exact exportTargets of Lean v4.37.1, Lake/CLI/Check.lean, compareIt.
primitive = """Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List
eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam""".split()
permitted = config["permitted_axioms"]
if set(permitted) - {"propext", "Quot.sound", "Classical.choice"}:
    sys.exit("unexpected axiom in config")
builtin = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"] if "Quot.sound" in permitted else []
targets = builtin + config["theorem_names"] + permitted + primitive + (config.get("definition_names") or [])

identity = dict(config=config, version=version, revision=revision, targets=targets)
record = out / "export.json"
if args.reuse_exports and identity != json.loads(record.read_text())["source"]:
    sys.exit("different revision, compiler or targets")
hashes = {}
for role in ["challenge", "solution"]:
    export = out / (role + ".ndjson")
    if not args.reuse_exports:
        with export.open("xb") as fp:
            sp.run(["lake", "env", "leanexport", config[role + "_module"], "--", *targets],
                   stdout=fp, check=True)
    digest = hashlib.sha256()
    with export.open("rb") as f:
        for chunk in iter(lambda: f.read(1024**2), b""):
            digest.update(chunk)
    hashes[role] = digest.hexdigest()
    print(role, export.stat().st_size, hashes[role], flush=True)
if args.reuse_exports:
    if hashes != json.loads(record.read_text())["sha256"]:
        sys.exit("modified export")
else:
    record.write_text(json.dumps(dict(source=identity, sha256=hashes), indent=2) + "\n")

nanoda = out / "nanoda.json"
nanoda.write_text(json.dumps(dict(use_stdin=False, export_file_path=str(export),
    permitted_axioms=permitted, unpermitted_axiom_hard_error=True,
    num_threads=1, nat_extension=True, string_extension=True)))
checks = {
    "compare": ["lake", "comparator", "--config", args.config, "--inadvisably-no-sandbox",
                "--challenge-from-export", out / "challenge.ndjson",
                "--solution-from-export", export],
    "leanchecker-paranoid": [bin_dir / "leanchecker-paranoid", "--silent", "--from-export", export],
    "lean4lean": [bin_dir / "lean4lean", "--import", export],
    "nanoda": [bin_dir / "nanoda_bin", nanoda],
    "con-leche": [bin_dir / "con-leche", "--jobs=1", export],
    "con-ron": [bin_dir / "con-ron", "--jobs=1", export],
}

first = 0
for name in args.only or checks:
    then = time.monotonic()
    print(name, "start", time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), flush=True)
    with (out / (name + ".log")).open("ab") as fp:
        rc = sp.run(checks[name], stdout=fp, stderr=sp.STDOUT).returncode
    first = first or rc
    print(name, "exit", rc, "seconds", round(time.monotonic() - then, 1), flush=True)
sys.exit(first)
