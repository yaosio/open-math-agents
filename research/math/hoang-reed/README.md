# Hoàng–Reed directed-cycle reduction

Target: `opg-hoand-reed-conjecture.R3.H2.R1.H1.R1.H1`.

Complete ordinary [proof](notes/PROOF.md), independently audited. [Lean source](source/H1.lean) passed **kernel verification against the exact upstream H1 statement and definitions** using a minimal import set in [StandaloneCheck.lean](source/StandaloneCheck.lean): 27.336 seconds, axioms `[propext, Classical.choice, Quot.sound]`. The full upstream import-chain check is still in progress; no LTS acceptance claimed.

This is formalization of the k=2 leaf of a known theorem, not a new proof of the full conjecture. Lean v4.33.1; Mathlib pinned at `0df444a360eaa60ab8c11dca51a86af692955474`. H1.lean SHA256: `ec49b763c9953f24af4d376b9f0a86a1be6db2d5b665f205f9b10cb5b66f04be`.

Source: [LTS step](https://lefttosolve.com/p/opg-hoand-reed-conjecture.R3.H2.R1.H1.R1.H1). Upstream reduction #391441.
