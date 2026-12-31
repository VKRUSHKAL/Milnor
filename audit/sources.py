"""Check provenance and reproducibility of the source distribution.

Run from the project root. Standard Python 3.10 or later suffices.
The optional --upstream path points to a local quantum-topology Git repository.
The Lean proof imports none of the scripts or reports.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import difflib

QT = "4934c65b02a1a91fbdcd7ddc4a69bfd1e335ccbf"
ML = "0df444a360eaa60ab8c11dca51a86af692955474"
EDITED = {
    "Canon/Lemmas/Brouwer/FixedPoint.lean",
    "Canon/Lemmas/Analysis/GaussLinking.lean",
}
NOTICE = b"""\
/- Import-only adaptation for the positive genus verification.
   Quantum topology in Lean, copyright 2026 Anthropic PBC, Apache-2.0.
   Replaced the umbrella Mathlib import with the modules below. -/
"""


def require(test, message):
    if not test:
        raise SystemExit(message)


SLICING = "Canon/Lemmas/Bordism/SlicingEuler.lean"
CUT = "Canon/Lemmas/Bordism/CutEuler.lean"


PATCHES = {
    SLICING: "SlicingEuler",
    "Canon/Lemmas/Knot/SeifertAlgorithm/Main.lean": "Main-comparison",
    "Canon/Lemmas/Diagram/BumpLift.lean": "BumpLift-comparison",
}


def original_bytes(path, content):
    if path in PATCHES:
        key = PATCHES[path]
        raw = Path(f"upstream/{key}.lean.orig").read_bytes()
        diff = difflib.unified_diff(raw.decode().splitlines(True), content.decode().splitlines(True),
                                    fromfile="a/" + path, tofile="b/" + path)
        require("".join(diff) == Path(f"upstream/{key}.diff").read_text(),
                f"The documented changes differ from {path}")
        return raw
    if path not in EDITED:
        return content
    pattern = re.escape(NOTICE) + rb"(?:import Mathlib\.[A-Za-z0-9_.]+\n)+"
    original, n = re.subn(pattern, b"import Mathlib\n", content)
    require(n == 1, f"Unexpected import edit in {path}")
    return original


def git_id(contents):
    return hashlib.sha1(f"blob {len(contents)}\0".encode() + contents).hexdigest()


def compare_upstream(repo, expected):
    output = subprocess.check_output(
        ["git", "-C", str(repo), "ls-tree", "-r", QT, "--", "library/Canon"]
    )
    source = {}
    for line in output.decode().splitlines():
        fields, name = line.split("\t")
        source[name.removeprefix("library/")] = fields.split()[2]
    for name, oid in expected.items():
        require(source.get(name) == oid, f"{name} differs from the named Git commit")
    print(f"All {len(expected)} upstream object IDs agree with Git commit {QT}")


def check_sources(repo):
    ids = {}
    for line in Path("audit/canon-files.tsv").read_text().splitlines():
        name, oid, sha = line.split("\t")
        local = Path(name).read_bytes()
        require(hashlib.sha256(local).hexdigest() == sha, f"Local digest differs for {name}")
        require(git_id(original_bytes(name, local)) == oid, f"Upstream digest differs for {name}")
        ids[name] = oid
    files = {p.as_posix() for p in Path("Canon").rglob("*.lean")}
    require(files == (set(ids) | {CUT}) and SLICING in ids, "Unexpected source list in Canon/")
    require(EDITED <= files, "One or both of the import-only adaptations are missing")
    print(f"{len(ids)} Canon source files verified against the inventory")
    print(f"{len(ids)-len(EDITED)-len(PATCHES)} byte-identical upstream sources, {len(EDITED)} import-only edits.")
    print("Three documented patches verified. CutEuler is a local adaptation.")
    if repo:
        compare_upstream(repo, ids)
        for p in ("NOTICE", "ATTRIBUTION.md", "LICENSE", "LICENSE-CC-BY-4.0",
                  "third_party/mathlib/LICENSE"):
            expected = subprocess.check_output(["git", "-C", str(repo), "show", QT + ":" + p])
            require((Path("upstream")/p).read_bytes() == expected, f"Upstream notice differs for {p}")
        print("Five original legal and attribution files verified at that commit.")

    manifest = json.loads(Path("lake-manifest.json").read_text())
    ml = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    require(ml["rev"] == ML and ML in Path("lakefile.lean").read_text(), "Unexpected Mathlib")
    require(Path("lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1",
            "Unexpected Lean version")
    listed = set()
    for line in Path("audit/project-files.tsv").read_text().splitlines():
        name, sha = line.split("\t")
        require(hashlib.sha256(Path(name).read_bytes()).hexdigest() == sha,
                f"Digest differs for {name}")
        require(name not in listed, f"Duplicate file {name}")
        listed.add(name)
    local = {str(x) for root in ("Positive", "Correspondence", "audit", "replay")
             for x in Path(root).rglob("*.lean") if ".lake" not in x.parts}
    local |= {str(x) for x in Path(".").glob("*.lean")}
    require(local | {CUT, "lakefile.lean", "lean-toolchain", "lake-manifest.json"} <= listed,
            "Source file missing from the inventory")
    print(f"{len(listed)} project sources, references and configuration files match the inventory")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path)
    args = parser.parse_args()
    check_sources(args.upstream)
