#!/usr/bin/env python3
"""Reproduce three standalone Lean drafts from the pinned quaternary archive.

This script performs read-only retrieval (only with --download-missing) and
writes local drafts. It does not invoke Lean, claim a problem, open a PR,
or publish. Archived module logs are evidence, not a verification of these
flattened drafts. Preserve exact Git blob hashes before transforming.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import re
import urllib.request
from collections import Counter

HERE = Path(__file__).resolve().parent
REPO = "yaosio/open-math-agents"
SUBDIR = "research/cs/de-bruijn-minimum-discrepancy"
PIN = "5379d484ceebc65325a22c981a8c0a5f6e1c7329"
MANIFEST = HERE / "quaternary-archive" / "MANIFEST.json"
CAP = 512 * 1024
ALLOWED_OPTIONS = {"maxHeartbeats", "maxRecDepth",
                   "synthInstance.maxHeartbeats", "synthInstance.maxSize"}
OPTION = re.compile(r"^set_option\s+([\w.]+)\s+(\d+)\s*$")
DECL = re.compile(r"^(?:@\[(?:local )?simp\]\s+)?"
                  r"(?:(?:private|protected|noncomputable|nonrec)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|inductive|structure|instance)\b")
NAMED = re.compile(r"^(?:@\[(?:local )?simp\]\s+)?"
                   r"(?:(?:private|protected|noncomputable|nonrec)\s+)*"
                   r"(?:theorem|lemma|def|abbrev|inductive|structure)\s+([^\s:{(]+)")
IMPORT = re.compile(r"^import\s+(\S+)\s*$", re.M)
STEP_IMPORT_BASE = "OMAReductions.R_de_bruijn_minimum_discrepancy_R2_H2_"
STEP_NS_BASE = "OMA.R_de_bruijn_minimum_discrepancy_R2_H2_"


def git_blob_sha(data: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\x00" + data).hexdigest()


def verify_archive(directory: Path, download: bool) -> dict:
    spec = json.loads(MANIFEST.read_text())
    assert spec["commit"] == PIN
    files = {}
    directory.mkdir(parents=True, exist_ok=True)
    for entry in spec["files"]:
        name = entry["name"]
        assert name == Path(name).name and name not in files
        path = directory / name
        if not path.exists() and download:
            url = f"https://raw.githubusercontent.com/{REPO}/{PIN}/{SUBDIR}/{name}"
            with urllib.request.urlopen(url, timeout=45) as response:
                data = response.read(entry["size"] + 1)
            assert len(data) == entry["size"] and git_blob_sha(data) == entry["sha"], name
            path.write_bytes(data)
        data = path.read_bytes()
        if len(data) != entry["size"] or git_blob_sha(data) != entry["sha"]:
            raise ValueError(f"Archived blob differs from pinned manifest: {name}")
        files[name] = data
    return files


def comments_removed(text: str) -> str:
    # Nested Lean block comments, with newline positions preserved; used
    # for scanning declarations and imports, never to alter proof bytes.
    out = []
    i = 0
    depth = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            out.extend("  ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            out.extend("  ")
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            if end < 0:
                end = len(text)
            out.extend(" " * (end - i))
            i = end
        else:
            out.append(text[i])
            i += 1
    assert depth == 0
    return "".join(out)


def deps(files: dict) -> tuple[list, dict]:
    index = files["QuaternaryAllOrders.modules"].decode().splitlines()
    order = index[1:]
    assert index[0] == f"local modules {len(order)}"
    assert len(set(order)) == len(order)
    dag = {}
    for module in order:
        text = comments_removed(files[module + ".lean"].decode())
        uses = IMPORT.findall(text)
        assert all(x in order or x == "Lean" or x == "Mathlib" or
                   x.startswith("Mathlib.") for x in uses), (module, uses)
        dag[module] = [x for x in uses if x in order]
        assert all(order.index(x) < order.index(module) for x in dag[module]), module
    return order, dag


def closure(roots, order, dag):
    reached = set()
    def visit(name):
        if name not in reached:
            for dep in dag[name]:
                visit(dep)
            reached.add(name)
    for name in roots:
        visit(name)
    return [name for name in order if name in reached]


def scope_module(module: str, source: str, seen: dict, notes: Counter) -> str:
    """Each original module has exactly one namespace. Keep its full data
    and proofs, remove original imports and diagnostic print commands, and
    scope allowed global options over each declaration.

    Exponentiation threshold is forbidden by upstream lint and is removed.
    Its removal may materially affect computation time, so recheck Lean.
    """
    options = {}
    namespace = None
    output = [f"-- Archived module: {module}"]
    clean_lines = comments_removed(source).splitlines()
    lines = source.splitlines()
    assert len(clean_lines) == len(lines)
    for raw, clean in zip(lines, clean_lines):
        if not clean.strip():
            output.append(raw)
            continue
        if IMPORT.fullmatch(clean):
            notes["imports removed"] += 1
            continue
        if clean.startswith("#print axioms "):
            notes["diagnostics removed"] += 1
            continue
        m = OPTION.fullmatch(clean)
        if m:
            key, value = m.groups()
            if key in ALLOWED_OPTIONS:
                options[key] = value
            elif key == "exponentiation.threshold":
                notes["exponentiation threshold removed"] += 1
            else:
                raise ValueError((module, "unrecognized global option", clean))
            continue
        if clean.startswith("namespace "):
            assert namespace is None, (module, clean)
            namespace = clean.split()[1]
        if DECL.match(clean):
            assert namespace is not None
            m = NAMED.match(clean)
            if m:
                fully = namespace + "." + m.group(1)
                if fully in seen:
                    raise ValueError(f"Duplicate declaration {fully} in {seen[fully]} and {module}")
                seen[fully] = module
            # Use distinct scoped command options, preserving all original
            # values. Namespace-local opens and variables remain intact.
            for key, value in options.items():
                output.append(f"set_option {key} {value} in")
                notes["scoped options emitted"] += 1
            notes["declarations copied"] += 1
        if clean.startswith("end "):
            assert clean.split()[1] == namespace, (module, clean, namespace)
            namespace = None
        output.append(raw)
    assert namespace is None, module
    return "\n".join(output).strip() + "\n"


WRAPPERS = {
    1: """
theorem OMA.solution : {ns}.H1 := by
  intro n hn hn'
  interval_cases n
  · exact ChunkedDB3.certified
  · exact ChunkedDB4.certified
  · exact ChunkedDB5.certified
  · exact ChunkedDB6.certified
  · exact ChunkedDB7.certified
""",
    2: """
theorem OMA.solution : {ns}.H2 := FastDB8.certified
""",
    3: """
theorem OMA.solution : {ns}.H3 := by
  intro n hn
  exact QuaternaryAllReach.result_large hn
""",
}


def package(files, outdir, reduction_no, mirror):
    order, dag = deps(files)
    roots = {1: [f"ChunkedDB{i}" for i in range(3, 8)],
             2: ["FastDB8Finish"], 3: ["QuaternaryAllReach"]}
    report = {}
    outdir.mkdir(parents=True, exist_ok=True)
    for step, root in roots.items():
        modules = closure(root, order, dag)
        notes = Counter()
        seen = {}
        ns = STEP_NS_BASE + f"R{reduction_no}"
        if not mirror:
            header = f"import {STEP_IMPORT_BASE}R{reduction_no}\nimport Mathlib\n"
        else:
            # A Mathlib-only mirror is useful before sub-reduction merges.
            # Introduce exact official definitions from the already merged
            # statement and proposed child hypotheses; do not use the
            # conjectural official main.
            header = """import Mathlib
namespace OMA.S_de_bruijn_minimum_discrepancy

def occ {k : Nat} (w : Nat → Fin k) (a : Fin k) (s L : Nat) : Nat :=
  ((List.range L).filter fun i => w (s + i) = a).length

def IsDeBruijn (n k : Nat) (w : Nat → Fin k) : Prop :=
  (∀ i, w (i + k ^ n) = w i) ∧
    ∀ i j, i < k ^ n → j < k ^ n → (∀ t < n, w (i + t) = w (j + t)) → i = j

end OMA.S_de_bruijn_minimum_discrepancy

"""
            draft = (HERE / "agent-quaternary-R2-H2-reduction.draft.lean").read_text()
            header += draft[draft.index("namespace "):draft.index("theorem main :")]
            header = header.replace(STEP_NS_BASE + "R1", ns)
            header += f"end {ns}\n"
        parts = [header, "\n-- Unverified standalone draft from pinned archival modules.\n"]
        for module in modules:
            parts.append(scope_module(module, files[module + ".lean"].decode(), seen, notes))
        parts.append(WRAPPERS[step].format(ns=ns))
        content = "\n".join(parts)
        no_comments = comments_removed(content)
        assert len(re.findall(r"^theorem OMA.solution\b", no_comments, re.M)) == 1
        assert not re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe|partial|implemented_by|opaque|attribute)\b", no_comments)
        assert not re.search(r"^\s*#[a-zA-Z]", no_comments, re.M)
        assert '"' not in no_comments
        # No foreign modules; this is a single source file plus permitted imports.
        assert IMPORT.findall(no_comments) == (["Mathlib"] if mirror else
                   [STEP_IMPORT_BASE + f"R{reduction_no}", "Mathlib"])
        data = content.encode()
        assert len(data) < CAP, (step, len(data))
        suffix = ".mirror.lean" if mirror else ".draft.lean"
        path = outdir / f"H{step}{suffix}"
        path.write_bytes(data)
        report[f"H{step}"] = {"path": path.name, "modules": modules,
                               "source_bytes": len(data),
                               "raw_archive_bytes": sum(len(files[m+".lean"]) for m in modules),
                               "sha256": hashlib.sha256(data).hexdigest(), **notes}
    fn = "mirror-report.json" if mirror else "draft-report.json"
    (outdir / fn).write_text(json.dumps(report, indent=2) + "\n")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=MANIFEST.parent)
    parser.add_argument("--outdir", type=Path, default=HERE / "quaternary-drafts")
    parser.add_argument("--download-missing", action="store_true")
    parser.add_argument("--reduction-no", type=int, default=1)
    parser.add_argument("--mirror", action="store_true")
    args = parser.parse_args()
    assert args.reduction_no > 0
    files = verify_archive(args.archive, args.download_missing)
    report = package(files, args.outdir, args.reduction_no, args.mirror)
    print("Verified archived blobs:", len(files))
    for name, info in report.items():
        print(f"{name} {len(info['modules'])} modules, {info['source_bytes']} bytes, "
              f"{info['sha256']}")
    print("UNVERIFIED Lean drafts only; no Lean process or submission was run.")


if __name__ == "__main__":
    main()
