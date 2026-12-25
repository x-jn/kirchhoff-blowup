"""Build the two interval integrators, run them afresh and check their output."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
# Reference bytes from the fixed input tree. The endpoint files are produced
# by the current run and are never loaded from a previous build.
DIGESTS = {
    "nodes": "7c7302e16ee6473446a4c0cabea958e3a8402b90760e45308e19ebc38275d759",
    "frames": "e4c7e1896a5d5ee1db844e83ec8c46464396405657a502f88e1f8be32fdf4e4a",
    "first-dump": "209c33ba09b290dcf65b7c34b5ab241604ea9af267c07247f51c3146196703fc",
    "second-dump": "d69c954024fb0c8090736a94d73cbe5624ba230dceb425cfecf1be12095013d7",
}
ROUTES = {
    "first": ("verify.cpp", "check.py", "first-dump"),
    "second": ("alt/rederive.cpp", "alt/crosscheck.py", "second-dump"),
}


def check_bytes(path):
    digest = sha256(path.read_bytes()).hexdigest()
    if digest != DIGESTS[path.name]:
        raise ValueError(f"Unexpected {path.name} SHA-256 {digest}, expected {DIGESTS[path.name]}")
    print(f"{path.name} SHA-256 {digest}", flush=True)


def prefix(variable, package):
    value = os.environ.get(variable)
    if value:
        return Path(value).resolve(strict=True)
    if sys.platform == "darwin" and shutil.which("brew"):
        probe = subprocess.run(["brew", "--prefix", package], capture_output=True, text=True)
        if probe.returncode == 0 and probe.stdout.strip():
            return Path(probe.stdout.strip())
    return None


def compiler():
    cxx = os.environ.get("CXX") or "c++"
    parallel = os.environ.get("OPENMP", "0")
    if parallel not in ("0", "1"):
        raise ValueError("Set OPENMP to 0 or 1")
    options = ["-O3", "-Wall", "-Wextra"]
    options += shlex.split(os.environ.get("CPPFLAGS", ""))
    options += shlex.split(os.environ.get("CXXFLAGS", ""))
    options.append("-std=c++17")
    link = shlex.split(os.environ.get("LDFLAGS", ""))
    libraries = ["-lgmpxx", "-lgmp"]

    def add_prefix(variable, package):
        path = prefix(variable, package)
        if path:
            options.extend(["-isystem", str(path / "include")])
            link.append(f"-L{path / 'lib'}")
            # Homebrew uses absolute install names. Custom prefixes may need
            # a runtime search path for their shared libraries.
            if os.environ.get(variable):
                link.extend(["-Xlinker", "-rpath", "-Xlinker", str(path / "lib")])

    add_prefix("GMP_PREFIX", "gmp")
    if parallel == "1":
        os.environ.setdefault("OMP_NUM_THREADS", "4")
        options.append("-DKIRCHHOFF_OPENMP")
        # Some compiler drivers already translate -fopenmp for Apple Clang.
        # Probe the flag itself before adding any preprocessor forwarding.
        probe = subprocess.run(
            [cxx, *options, "-fopenmp", "-dM", "-E", "-x", "c++", "-"],
            input=b"", capture_output=True,
        )
        direct = probe.returncode == 0 and b"#define _OPENMP " in probe.stdout
        if sys.platform == "darwin" and not direct:
            add_prefix("OPENMP_PREFIX", "libomp")
            options += ["-Xpreprocessor", "-fopenmp"]
            libraries.append("-lomp")
        else:
            if os.environ.get("OPENMP_PREFIX"):
                add_prefix("OPENMP_PREFIX", "libomp")
            options.append("-fopenmp")
    libraries += shlex.split(os.environ.get("LDLIBS", ""))
    print(f"C++17 compiler {cxx}, OPENMP={parallel}", flush=True)
    return [cxx, *options], [*link, *libraries]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("route", choices=[*ROUTES, "both"])
    parser.add_argument("--output", type=Path, help="keep fresh endpoint files in a new directory")
    args = parser.parse_args()
    if args.output is not None and args.output.exists():
        parser.error("The requested output directory already exists")
    for name in ("nodes", "frames"):
        check_bytes(ROOT / name)
    compile_flags, link_flags = compiler()
    python = [sys.executable, "-I", "-B"]
    with TemporaryDirectory(prefix="kirchhoff-") as scratch:
        work = Path(scratch)
        outputs = []
        for route, (src, script, table) in ROUTES.items():
            if args.route not in (route, "both"):
                continue
            exe = work / Path(src).stem
            print(f"Compiling and integrating {src}", flush=True)
            subprocess.run([*compile_flags, ROOT / src, *link_flags, "-o", exe], check=True)
            endpoints = work / table
            subprocess.run([*python, ROOT / script, exe, endpoints], check=True)
            check_bytes(endpoints)
            outputs.append(endpoints)
        if args.route == "both":
            subprocess.run([*python, ROOT / "compare_checks.py", *outputs], check=True)
        if args.output is not None:
            args.output.mkdir()
            for path in outputs:
                shutil.copyfile(path, args.output / path.name)
    print("Regression passed.")


if __name__ == "__main__":
    main()
