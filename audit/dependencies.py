"""Check the installed Mathlib sources and their dependencies against the lock file.

In the source bundle this uses local source inventories and needs no Git
or network access. In the standard project it reads the pinned Git checkouts.
This script is a convenience, independent of the proof.
"""
from hashlib import sha256, sha1
import argparse
import json
from pathlib import Path
import subprocess as sp
import sys


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def git(directory, *args):
    return sp.check_output(["git", "-C", str(directory), *args])


def blob(content):
    return sha1(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest()


def compare_git(locked, directory, inventory):
    regular = {}
    links = []
    for name, pkg in locked.items():
        repo = directory / name
        records = git(repo, "ls-tree", "-r", "-z", pkg["rev"]).split(b"\0")[:-1]
        for rec in records:
            header, path = rec.decode().split("\t", 1)
            mode, kind, oid = header.split()
            key = f"vendor/{name}/{path}"
            if mode == "120000":
                links.append(key)
                continue
            require(mode in ("100644", "100755") and kind == "blob", f"Unexpected entry {key}")
            regular[key] = oid
    require(regular == {k: v[1] for k, v in inventory.items()}, "Dependency Git objects differ")
    require(all(not n.endswith(".lean") for n in links), "A Lean source is a symlink")
    print(f"Compared all {len(regular)} regular files against the pinned Git trees.")
    for link in links:
        print(f"Unbundled alias {link}")


def local_check(locked, checkouts):
    src = Path("vendor")
    backup = Path("local-packages.json")
    active = Path(".lake/package-overrides.json")
    require(active.is_file() and active.read_bytes() == backup.read_bytes(),
            "Restore .lake/package-overrides.json from local-packages.json.")
    package_list = json.loads(backup.read_text())["packages"]
    overrides = {e["name"]: e for e in package_list}
    require(overrides.keys() == locked.keys() and len(package_list) == len(locked),
            "The local package list differs from the locked package list.")
    data = json.loads((src/"origins.json").read_text())
    origins = {e["name"]: e for e in data["sources"]}
    require(origins.keys() == locked.keys(), "Unexpected list of package sources")
    items = {}
    for line in (src/"files.tsv").read_text().splitlines():
        path, sha, oid = line.split("\t")
        require(path not in items, f"Duplicate path {path}")
        items[path] = (sha, oid)
    total = 0
    for name, pkg in locked.items():
        e = overrides[name]
        orig = origins[name]
        require((orig["commit"], orig["url"]) == (pkg["rev"], pkg["url"]),
                f"Lock file mismatch for {name}")
        require(e["type"] == "path" and e["dir"] == f"vendor/{name}" and
                all(e[k] == pkg[k] for k in ["configFile", "manifestFile", "scope", "inherited"]),
                f"Unexpected local override for {name}")
        paths = [p for p in items if p.startswith(f"vendor/{name}/")]
        require(len(paths) == orig["files"], f"Unexpected total for {name}")
        lean = 0
        for path in paths:
            data = Path(path).read_bytes()
            require((sha256(data).hexdigest(), blob(data)) == items[path],
                    f"Source differs from inventory at {path}")
            lean += int(path.endswith(".lean"))
        require(lean == orig["lean"], f"Unexpected Lean source count in {name}")
        total += len(paths)
        print(f"{name:18} {pkg['rev']}  {len(paths):4} files  {lean:4} Lean")
    require(total == len(items), "Unexpected package in inventory")
    print(f"Verified {total} files in {len(locked)} packages, with local paths for Lake.")
    if checkouts is not None:
        compare_git(locked, checkouts, items)


def checkout_check(locked):
    for name, pkg in locked.items():
        p = Path(".lake/packages")/name
        require((p/".git").exists(), f"Build the project first. Missing checkout at {p}")
        require(git(p, "rev-parse", "HEAD").decode().strip() == pkg["rev"],
                f"Wrong checkout at {p}")
        require(not git(p, "status", "--porcelain", "--untracked-files=no"),
                f"Changes to tracked sources at {p}")
        print(f"{name:18} {pkg['rev']}")
    print(f"Verified {len(locked)} package revisions and tracked files.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--git-packages", type=Path,
                        help="With bundled sources, compare against the .lake/packages of a normal checkout")
    args = parser.parse_args()
    entries = json.loads(Path("lake-manifest.json").read_text())["packages"]
    locked = {e["name"]: e for e in entries}
    require(len(locked) == len(entries), "Duplicate dependency in manifest")
    if Path("local-packages.json").is_file():
        local_check(locked, args.git_packages)
    else:
        require(args.git_packages is None, "Run --git-packages in the archive with vendor sources")
        checkout_check(locked)


if __name__ == "__main__":
    try:
        main()
    except (OSError, sp.CalledProcessError) as error:
        sys.exit(str(error))
