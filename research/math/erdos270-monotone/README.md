# Monotone Erdős 270 research

This does not settle the original irrationality conjecture for every nondecreasing divergent f.

- [PERIODIC-TRANSCENDENCE.md](PERIODIC-TRANSCENDENCE.md): complete ordinary proof of transcendence for every eventually affine-periodic increment pattern, independently audited.
- [CORRIDOR.md](CORRIDOR.md): ordinary irrationality proof for higher integer-slope corridors, including nonperiodic sequences and growing small deficits on windows, independently audited.
- [STATUS.md](STATUS.md): exact rational-path dynamics, sharper denominator lattice, linear-growth obstruction, and limits.
- lean/Plateau.lean, lean/Lattice.lean, lean/Corridor.lean: Lean 4.33.1/Mathlib checked elementary telescoping, strengthened exact binomial LCM identity, and divisible integer-slope chain; standard axioms only. Logs under logs/. The analytic proofs themselves are ordinary mathematics, not complete Lean formalizations.
- source/jump_dynamics.py: exact Fraction-based plateau jump solver and reproducible same-input benchmark (run with Python 3).
- source/lattice_bound.py: exact small LCM identities and logarithmic savings benchmark.
- source/gosper_probe.py: finite symbolic diagnostic (SymPy 1.14), superseded by general no-telescoping proof in PERIODIC-TRANSCENDENCE.md; no need to rerun the 400 tests.
- [Prior 2025 paper](https://arxiv.org/abs/2504.18712) and [affine case](https://github.com/clambro/erdos-270-transcendence) credited in the write-up. No priority claim.

Replay from this directory: python source/jump_dynamics.py; python source/lattice_bound.py. For Lean use the pinned compatible Mathlib build and imports in each module.
