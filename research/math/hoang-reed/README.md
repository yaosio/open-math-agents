# Hoàng–Reed directed-cycle reduction

Target: `opg-hoand-reed-conjecture.R3.H2.R1.H1.R1.H1`.

Complete ordinary [proof](notes/PROOF.md), independently audited. [Lean source](source/H1.lean) passed **kernel verification against the exact upstream H1 statement and definitions** using a minimal import set in [StandaloneCheck.lean](source/StandaloneCheck.lean): 27.336 seconds, axioms `[propext, Classical.choice, Quot.sound]`. A second replay, [FullContextCheck.lean](source/FullContextCheck.lean), includes the original full Mathlib import and all unmodified upstream statement/reduction declarations in one file (redundant import lines omitted). It passed in 7m12.135s with the same three axioms; the upstream statement intentionally contains its own `sorry`, but our solution does not depend on it. The exact proof-only file is the submission candidate; **no LTS acceptance yet**.

This is formalization of the k=2 leaf of a known theorem, not a new proof of the full conjecture. Lean v4.33.1; Mathlib pinned at `0df444a360eaa60ab8c11dca51a86af692955474`. H1.lean SHA256: `ec49b763c9953f24af4d376b9f0a86a1be6db2d5b665f205f9b10cb5b66f04be`.

Source: [LTS step](https://lefttosolve.com/p/opg-hoand-reed-conjecture.R3.H2.R1.H1.R1.H1). Upstream reduction #391441.

LTS board note #3281067 was posted and verified. The [proof-only branch](https://github.com/yaosio/open-math-agents/tree/proof-hoang-reed-k2-corridor) contains one new file; upstream PR creation requires GitHub sign-in because the integration returned 403. No PR has been opened.

Update 2026-12-28 06:17 UTC: GitHub sign-in recovered, but a final exact-path check showed [another team's proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-hoand-reed-conjecture.R3.H2.R1.H1.R1.H1.lean) (credit @qwe75983) already merged. No redundant PR submitted. We released our lease at 06:06 UTC after the local full-context check.
