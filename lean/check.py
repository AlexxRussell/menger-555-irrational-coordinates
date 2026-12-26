"""Check the proof with stock Lean and an existing Mathlib package directory."""

from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
ORDER = [
    "Menger." + name for name in (
        "Statement Hilbert Prefix Fusion Insert Matching Cochain Grid Miranda "
        "Boxes Separate Upper Signs Plane Lower Cover Refine Layers Partitions"
    ).split()
] + ["Menger", "MengerDimension", "Verify"]
EXPECTED = {
    "frozen_cover_statement", "Menger.dimension_exact",
    "Menger.new_scottish_book_555", "Menger.miranda", "Menger.dimension_equivalence",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def hashes():
    return {
        p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest()
        for p in [*ROOT.glob("*.lean"), *(ROOT / "Menger").glob("*.lean")]
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages",
                        help="directory with the prebuilt packages in lake-manifest.json")
    parser.add_argument("--quick", action="store_true",
                        help="compile and audit the theorem statements only, skipping leanchecker")
    opts = parser.parse_args()
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()
    tools = Path(prefix) / "bin"
    version = subprocess.check_output([tools / "lean", "--version"], cwd=ROOT, text=True).strip()
    print(version, flush=True)
    if not version.startswith("Lean (version 4.33.1,"):
        raise SystemExit("Expected stock Lean 4.33.1")
    packages = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    paths = [opts.packages.resolve() / p["name"] / ".lake/build/lib/lean" for p in packages]
    if not (paths[0] / "Mathlib/Analysis/Normed/Lp/lpSpace.olean").is_file():
        raise SystemExit("Mathlib is missing. Run lake exe cache get or specify --packages.")
    sources = hashes()
    if set(sources) != {m.replace(".", "/") + ".lean" for m in ORDER}:
        raise SystemExit("Lean source list differs from the declared module list")
    with TemporaryDirectory(prefix="menger-lean-") as tmp:
        build = Path(tmp)
        (build / "Menger").mkdir()
        env = os.environ.copy()
        env["PATH"] = str(tools) + os.pathsep + env["PATH"]
        env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [build, *paths] if p.is_dir())

        def run(*args, capture=False):
            proc = subprocess.run(args, cwd=build, env=env, text=True,
                                  stdout=subprocess.PIPE if capture else None)
            if capture:
                print(proc.stdout, end="", flush=True)
            proc.check_returncode()
            return proc.stdout

        for mod in ORDER:
            print("Compiling", mod, flush=True)
            rel = mod.replace(".", "/")
            output = run(tools / "lean", "-DwarningAsError=true", "-t0", "-j2", "-R", ROOT,
                         "-o", build / (rel + ".olean"), ROOT / (rel + ".lean"), capture=True)
        records = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
        if {name for name, _ in records} != EXPECTED or len(records) != len(EXPECTED):
            raise SystemExit("Missing or unexpected axiom reports")
        for name, deps in records:
            extra = {s.strip() for s in deps.split(",")} - ALLOWED
            if extra:
                raise SystemExit(f"Unexpected axioms in {name}: {extra}")
        if not opts.quick:
            for mod in ORDER:
                print("Checking", mod, flush=True)
                run(tools / "leanchecker", mod)
            for mod in ["MengerDimension", "Verify"]:
                print("Fresh replay", mod, flush=True)
                run(tools / "leanchecker", "--fresh", mod)
    if sources != hashes():
        raise SystemExit("Lean sources changed during verification")
    print("Compilation and axiom checks passed." if opts.quick else
          "Compilation, axiom checks and kernel replay passed.")


if __name__ == "__main__":
    main()
