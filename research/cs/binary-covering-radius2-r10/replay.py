#!/usr/bin/env python3
"""Validate the archive and recreate its original runnable file layout.

No programs in this archive are executed by this script.
"""
import argparse
import csv
import hashlib
import pathlib
import shutil
import stat
import sys

ROOT = pathlib.Path(__file__).resolve().parent
CONTROL = {"README.md", "replay.py", "PROOF-INDEX.md", "MANIFEST.tsv"}
FIELDS = ("original_path", "archive_path", "mode", "git_blob_sha", "bytes")

def safe_relative(name):
    p = pathlib.PurePosixPath(name)
    if not name or p.is_absolute() or ".." in p.parts or p.as_posix() != name:
        raise ValueError(f"Unsafe relative path: {name!r}")
    return p

def manifests():
    return sorted(p for p in [ROOT / "MANIFEST.tsv", *ROOT.glob("[0-9][0-9]-*/**/MANIFEST.tsv")] if p.is_file())

def index():
    rows = {}
    for manifest in manifests():
        with manifest.open(encoding="utf-8", newline="") as handle:
            reader = csv.DictReader(handle, delimiter="\t")
            if tuple(reader.fieldnames or ()) != FIELDS:
                raise ValueError(f"Bad header in {manifest}")
            for row in reader:
                name = safe_relative(row["original_path"]).as_posix()
                source = manifest.parent / safe_relative(row["archive_path"])
                if name in rows:
                    raise ValueError(f"Duplicate original path: {name}")
                mode = row["mode"]
                if mode not in ("100644", "100755"):
                    raise ValueError(f"Unsupported Git mode {mode}: {name}")
                sha = row["git_blob_sha"]
                if len(sha) != 40 or any(c not in "0123456789abcdef" for c in sha):
                    raise ValueError(f"Bad Git blob SHA: {name}")
                rows[name] = (source, sha, int(row["bytes"]), mode)
    if not rows:
        raise ValueError("No archive manifests found")
    # Landmark proof duplicates share their original blobs. New or revised
    # loose files are kept separately, not asserted to be manifest-verified.
    loose = {}
    for source in sorted(ROOT.iterdir()):
        if not source.is_file() or source.name.startswith(".") or source.name in CONTROL:
            continue
        if source.name in rows:
            expected = rows[source.name][1]
            if blob_hash(source) == expected:
                continue
        mode = "100755" if source.stat().st_mode & stat.S_IXUSR else "100644"
        loose[source.name] = (source, None, None, mode)
    return rows, loose

def blob_hash(path):
    size = path.stat().st_size
    digest = hashlib.sha1(f"blob {size}\0".encode("ascii"))
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()

def validate(rows):
    checked = 0
    loose = 0
    for name, (source, sha, size, mode) in sorted(rows.items()):
        if not source.is_file() or source.is_symlink():
            raise ValueError(f"Missing/non-regular archive file: {source}")
        if sha is None:
            loose += 1
            continue
        if source.stat().st_size != size or blob_hash(source) != sha:
            raise ValueError(f"Archive hash/size mismatch: {source}")
        checked += 1
    return checked, loose

def stage(rows, target):
    target = target.resolve()
    if target == ROOT or ROOT in target.parents:
        raise ValueError("Stage outside the research archive in a separate directory")
    if target.exists() and (not target.is_dir() or any(target.iterdir())):
        raise ValueError(f"Output directory is not empty: {target}")
    target.mkdir(parents=True, exist_ok=True)
    for name, (source, sha, size, mode) in sorted(rows.items()):
        path = target / safe_relative(name)
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, path)
        path.chmod(0o755 if mode == "100755" else 0o644)
        if sha and blob_hash(path) != sha:
            raise ValueError(f"Staging hash mismatch: {path}")
    return target

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", nargs="?", type=pathlib.Path,
                        help="separate empty directory for the original layout")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--verify-only", action="store_true")
    mode.add_argument("--find", help="find an original filename (case-insensitive substring)")
    parser.add_argument("--snapshot-only", action="store_true",
                        help="stage only the manifest-verified checkpoint, not later loose files")
    args = parser.parse_args()
    if args.destination is None and not (args.verify_only or args.find):
        parser.error("provide a destination, --verify-only, or --find")
    if args.destination is not None and (args.verify_only or args.find):
        parser.error("a destination cannot be combined with --verify-only or --find")
    try:
        rows, loose = index()
        selected = rows if args.snapshot_only else {**rows, **loose}
        if args.find:
            for name, (source, sha, size, mode) in sorted(selected.items()):
                if args.find.casefold() in name.casefold():
                    print(f"{name}\t{source.relative_to(ROOT)}")
            return 0
        checked, _ = validate(rows)
        revised = sorted(set(loose) & set(rows))
        print(f"Verified {checked} manifested files; {len(loose)} later/unmanifested loose files.")
        if revised:
            print("Loose overrides (not manifest-verified): " + ", ".join(revised))
            print("Use --snapshot-only to stage the original checkpoint versions.")
        if args.destination is not None:
            validate(selected)
            target = stage(selected, args.destination)
            print(f"Staged {len(selected)} files at {target}")
        return 0
    except (OSError, ValueError, KeyError) as exc:
        print(f"Replay archive error: {exc}", file=sys.stderr)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
