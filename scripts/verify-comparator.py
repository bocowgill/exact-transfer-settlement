#!/usr/bin/env python3
"""Run Comparator with Lean, con-ron, and NanoDa."""
import argparse
import json
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent


def run(*args, stdout=None):
    subprocess.run(args, cwd=ROOT, stdout=stdout, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--local",
        action="store_true",
        help="Build and compare trusted local sources with sandboxing disabled",
    )
    options = parser.parse_args()
    if not options.local and (
        platform.system() != "Linux" or shutil.which("bwrap") is None
    ):
        parser.error("Sandboxed Comparator requires Linux and Bubblewrap.")

    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip())
    checker = prefix / "bin/con-ron"
    nanoda = prefix / "bin/nanoda_bin"
    for binary in (checker, nanoda):
        if not binary.is_file():
            parser.error(f"Missing bundled checker {binary}")

    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    config["external_kernels"] = {
        "con-ron": [str(checker), "--jobs=2", "--verified"],
        "nanoda": [str(nanoda)],
    }
    with tempfile.TemporaryDirectory(prefix="fixed-market-comparator-") as temp:
        work = Path(temp)
        settings = work / "comparator.json"
        settings.write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
        cmd = ["lake", "comparator", "--config", str(settings)]
        if options.local:
            cmd.append("--inadvisably-no-sandbox")
        run(*cmd)


if __name__ == "__main__":
    main()
