# Binary covering radius 2, codimension 10

**Current mathematical result at this archive checkpoint:** `49 ≤ l₂(10,2) ≤ 50`. A hypothetical 50-point difference basis including zero corresponds to the requested 49-column code. The lower bound of 49 has an independent ordinary exact proof; Wu's known 50-column construction is the upper bound. **The original 49-column question is not settled** and no positive 49-column witness is claimed. The site currently checks positive constructions; local negative certificates are not accepted submissions.

Problem: [Left To Solve — binary covering radius 2, codimension 10](https://lefttosolve.com/cs/p/binary-covering-radius2-r10).

## Start here

- [Lower bound 49 — full proof chain](LOWER-BOUND-49.md), including the [independent projective classification repair](A49-INDEPENDENT-PROJECTIVE-CLASSIFICATION-REPAIR.md).
- [Whole A50 pair-multiplicity bound ≤10](A50-GLOBAL-MULTIPLICITY10.md).
- [A50 affine asymmetry theorem](A50-ASYMMETRY-THEOREM.md).
- [Low-multiplicity progress](04-a50-cap-three/README.md): rank-eight with maximum multiplicity three fully excluded in both XOR cases; further rank-four and rank-six cases excluded. See the [rank-eight closure](ASTRA-CAP3-RANK8-D68-CLOSURE.md), [nonzero-XOR audit](ASTRA-NONZERO-XOR-RANK8-AUDIT.md), [rank-six / rank-four high-D closures](ASTRA-CAP3-RANK6-HIGH-D-AND-RANK4-CLOSURES.md), and [additional rank-four closures](ASTRA-CAP3-RANK4-LOW-WEIGHT-HALVES.md).
- [Multiplicity-ten two-sided residual theorem](A50-T10-TWO-SIDED-RESIDUAL.md) and exact scoped exclusions.
- [Historical STATUS checkpoint](STATUS.md); many entries are intentionally intermediate or superseded. Read the later closure documents before relying on a pilot or an early claimed count.

## Browse by subject

| Folder | Contents | Original files |
|---|---|---:|
| [01 lower bound 48 columns](01-lower-bound-48-columns/README.md) | Earlier universal lower bounds through 48 columns. Historical proof, independently audited, superseded by the stronger lower bound 49. | 49 |
| [02 lower bound 49 columns](02-lower-bound-49-columns/README.md) | Exclusion of a 49-point F₂¹⁰ difference basis (48 nonzero columns). This establishes the current lower bound of 49 columns, not the impossibility of 49 columns. | 1,150 |
| [03 a50 structure and symmetry](03-a50-structure-and-symmetry/README.md) | Necessary structural conditions for a hypothetical 50-point difference basis (49 columns), including Walsh splits, parity/residue rigidity, and exclusion of affine symmetry. | 844 |
| [04 a50 cap three](04-a50-cap-three/README.md) | The Astra-assisted low-multiplicity case, maximum pair multiplicity 3. Contains independently verified rank cases, matrix bounds, moment reductions, and exact integer certificates. | 114 |
| [05 a50 high multiplicity](05-a50-high-multiplicity/README.md) | Global pair-multiplicity bounds and conditional branches, notably multiplicity 10 with independently replayable Fourier residual certificates. | 532 |
| [06 public notes](06-public-notes/README.md) | Concise Left To Solve progress notes kept in plain text for attribution and context. These are historical posts, not independent proofs of the full problem. | 4 |
| [07 construction and geometry](07-construction-and-geometry/README.md) | Geometric obstructions, quotient support and capacity classifications, restricted constructive searches, and the Wu 50-column baseline. A failed restricted search does not prove general nonexistence. | 402 |
| [08 other archived work](08-other-archived-work/README.md) | Cross-cutting auxiliary tools, computations, and reports not assigned to a specific proof branch. | 19 |

[All proof and research notes in one index](PROOF-INDEX.md). Each package also has a README linking its proofs and topics. Large packages are split by topic; each topic separates `proofs-and-notes/`, `source/`, `data-and-certificates/`, and `logs/`. The logs and restricted-search artifacts are kept for reproducibility, **not** as standalone proofs. A capped run, failed heuristic, LP pilot, or surviving relaxation is not a mathematical exclusion.

## Reproduce the work

Many historical Python/C++ programs and certificate instructions use the original flat filenames and shared imports. The archive is now organized for navigation, but their bytes are unchanged. Rebuild the original layout in a separate, empty directory:

```bash
# From this research folder (inside a local checkout of the branch)
python3 replay.py --verify-only
python3 replay.py ../covering-code-flat
cd ../covering-code-flat
# Choose an independent verifier from the corresponding proof's instructions.
python3 verify_astra_rank8_D68.py
```

The replay script reconstructs original relative paths, validates each original Git blob SHA and byte count, and keeps the repository untouched. It stages only files, and never executes computational code automatically. The proof-specific Markdown gives any C++ build commands, dependency requirements, or base64/gzip reconstruction steps. Start with a verifier rather than relaunching a search. Later loose files added at the research folder root are also staged, but are marked as unmanifested until archived by a future checkpoint. If a loose revision replaces a previously archived filename, both versions remain available: the organized copy is independently hash-verified, and the loose revision is staged by default. Use `--snapshot-only` to stage the exact organized checkpoint instead.

Find a historically named file:
```bash
python3 replay.py --find verify_astra_rank8_D68.py
```

The package/topic `MANIFEST.tsv` files are the durable map from each original path to its organized path, Git blob hash, byte count and file mode. All 3,115 original files are retained. A small set of landmark proof documents also remains at the root byte-for-byte so existing direct links stay usable. The original flat tree is permanently available in the [pre-organization snapshot](https://github.com/yaosio/open-math-agents/tree/c65f450aba562b7ea4bab4daf9a6013fabec99bc/research/cs/binary-covering-radius2-r10).

This is an ordinary exact research archive, not a Lean-formalized or accepted Left To Solve proof. Its claims are scoped to each document.
