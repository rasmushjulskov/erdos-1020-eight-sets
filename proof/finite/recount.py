#!/usr/bin/env python3
"""Run the optional arithmetic cross-check in an isolated temporary directory."""

from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import os
import shutil
import subprocess
import sys


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions for the recount")
    here = Path(__file__).resolve().parent
    records = (here / "inputs.sha256").read_text().splitlines()
    if len(records) != 7:
        raise ValueError("Expected six coefficient lists and the local distributions")
    with TemporaryDirectory(prefix="emc33-") as work:
        d = Path(work)
        (d / "data").mkdir()
        for line in records:
            h, name = line.split("  ", 1)
            if Path(name).name != name:
                raise ValueError("Expected a file name")
            data = (here / "data" / name).read_bytes()
            if hashlib.sha256(data).hexdigest() != h:
                raise ValueError(f"Checksum mismatch for {name}")
            (d / "data" / name).write_bytes(data)
        for f in ("sums.py", "profiles.py", "recount.cpp"):
            shutil.copyfile(here / f, d / f)

        def run(*cmd, **kwargs):
            subprocess.run(cmd, cwd=work, check=True, **kwargs)

        print("Preparing the 18,729 profiles and all lift instructions.", flush=True)
        run(sys.executable, "-B", "profiles.py")
        run(
            os.environ.get("CXX", "c++"),
            "-std=c++17",
            "-O3",
            "recount.cpp",
            "-o",
            "count",
        )
        print("Enumerating the sets in each projection.", flush=True)
        with (
            (d / "physical.in").open("rb") as src,
            (d / "physical.out").open("wb") as dest,
        ):
            run(str(d / "count"), stdin=src, stdout=dest)
        print(
            "Checking the six inequalities with exact rational arithmetic.", flush=True
        )
        run(sys.executable, "-B", "sums.py")


if __name__ == "__main__":
    main()
