#!/usr/bin/env python3
"""Check the compact source and, optionally, its frozen pre-port ZIP."""
import argparse
from difflib import unified_diff
import hashlib
import json
from pathlib import Path
import re
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
ENTRY = "Closure.PlanarCertifiedDecision"
IMPORT = re.compile(rb"(?m)^(?:public )?import (Closure\.[\w.]+)$")
ARCHIVE_SHA256 = "64804ece1cc2691afe2c3dd9271dd6849e3b6960ccd6d31e755ec45fd65b25b1"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def run(baseline):
    manifest = json.loads((ROOT / "verification" / "port-manifest.json").read_text())
    patch = (ROOT / "verification" / "port-adjustments.patch").read_bytes()
    require(digest(patch) == manifest["adjustments_sha256"], "Unexpected port adjustments")
    pending = [ENTRY]
    seen = set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        path = Path(*name.split(".")).with_suffix(".lean")
        content = (ROOT / path).read_bytes()
        require(digest(content) == manifest["modules"][name]["ported_sha256"], str(path))
        pending.extend(match.decode() for match in IMPORT.findall(content))

    require(seen == set(manifest["modules"]) and len(seen) == 288, "Dependency closure differs")
    actual = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*.lean")
              if not {".git", ".lake"}.intersection(p.relative_to(ROOT).parts)}
    expected = {entry["source"] for entry in manifest["modules"].values()} | {"Challenge.lean", "Solution.lean"}
    expected.add("Tests/Regression.lean")
    require(actual == expected, "Unexpected or missing Lean sources")
    for path in actual:
        source = ROOT / path
        data = source.read_bytes()
        require(not source.is_symlink() and data.split(b"\n", 1)[0] == b"module", path)
        lines = data.count(b"\n") + int(bool(data) and not data.endswith(b"\n"))
        require(lines <= 10000, f"File is too long: {path}")
        if path == "Challenge.lean":
            require(lines <= 1000 and len(data) <= 100 * 1024, "Challenge exceeds size limit")
            require(not IMPORT.findall(data), "Challenge imports a local proof module")
    for path, sha in manifest["surface_sha256"].items():
        require(digest((ROOT / path).read_bytes()) == sha, path)

    if baseline:
        require(digest(baseline.read_bytes()) == ARCHIVE_SHA256, "Unexpected Stage38D archive")
        with ZipFile(baseline) as archive:
            prefix = "polynomial-lie-closure/"
            frozen = json.loads(archive.read(prefix + "UNIFIED_SOURCE_SHA256.json"))["sha256"]
            actual_patch = []
            for module in sorted(manifest["modules"]):
                entry = manifest["modules"][module]
                name = entry["source"]
                original = archive.read(prefix + name)
                require(digest(original) == frozen[name] == entry["original_sha256"], name)
                header = re.match(rb"\A(?:import [A-Za-z0-9_.]+\n)+", original)
                require(header is not None, name)
                imports = re.sub(rb"^import ", b"public import ", header.group(), flags=re.M)
                expected = b"module\n\n" + imports + b"\n@[expose] public section\n" + original[header.end():]
                actual_patch.extend(unified_diff(expected.decode().splitlines(True),
                    (ROOT / name).read_text().splitlines(True), "a/" + name, "b/" + name))
            require("".join(actual_patch).encode() == patch, "Port differs from documented edits")
            for name in ("lean-toolchain", "lake-manifest.json"):
                require(archive.read(prefix + name) == (ROOT / name).read_bytes(), name)
    print(f"PASS: {len(actual)} modular Lean files, {len(seen)} modules in the solver import closure.")
    if baseline:
        print("PASS: all 288 originals match the Stage38D release manifest and archive.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", nargs="?", type=Path, help="original unified Stage38D ZIP")
    run(parser.parse_args().baseline)
