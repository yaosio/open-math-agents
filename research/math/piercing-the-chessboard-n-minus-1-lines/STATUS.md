# Keller chessboard conjecture

Active: https://lefttosolve.com/p/piercing-the-chessboard-n-minus-1-lines

No solution yet. Work is directed at the all-n lower bound n−1, not merely individual board sizes.

2026-12-30 initial work:
- Read original Lean statement, literature and board; actual affine straightness must be retained.
- Proved necessary central-square and hereditary private-ownership properties of a minimal counterexample; helper derived crossing-order obstruction.
- Proved exact rational slope interval criterion with at most four sample positions witnessing an impossible digital path.
- Exact rational enumeration: 816 feasible positive shallow 19-step increment words versus 524288 unconstrained; independently reproduced by prefix test.
- New complete generic trace enumerator; no upper/lower bound improvement for unrestricted lines claimed.

See [initial reductions](notes/2026-12-30-initial-reductions.md) and source scripts.

16:57 UTC: Exact global combinatorial reformulation: [grid transversal theorem](notes/grid-transversal-helly-four.md). Every nontransversal set of open grid cells has a witness of at most 4; forbidden triples satisfy determinant ≥ maximum L1 edge distance, and minimal forbidden quadruples are axis-aligned rectangle corners with at least one side 1. This reduces the original all-n question to chromatic number of an explicit 3/4-uniform hypergraph. Independently compared rational slope interval test against all triples through n=7 and four-obstructions through n=7. Hereditary replacement implies each exclusive-to-pair cell set in every corner smaller subboard contains one such witness. Ordinary proof, not Lean-checked or LTS accepted. Next attack: chromatic-number structural inequalities and stronger replacement constraints; no unrestricted solve yet.

17:13 UTC: [Global diagonal-width endpoint exclusion](notes/diagonal-width-endpoint.md). For a hypothetical generic smallest counterexample with n−2 lines, count distinct matching-diagonal levels per line, D. Boundary argument D≥2n; equality forces exactly four exceptional three-level lines whose extra cells are boundary-only; no corner monomers via inward cell contradiction. Remaining adjacent-corner pair cases excluded by edge parity for both board parities. Hence D≥2n+1, universal necessary restriction, not full proof. [Projection polynomial/vertex-cover constraints](notes/projection-polynomial-constraints.md) supplement this; exact abstract tile tests and level matching scripts archived.

17:26 UTC: [Inward charging](notes/inward-charging.md) unifies the forbidden-triple test with boundary counts: a complete diagonal level restricts interior offsets to its two neighbors; tight third-level boundary cells have inward obligations requiring duplicate endpoints or non-tight shielding. Excluded both branches of single-defect case analytically, so D≥2n+2; all-tight case stronger D≥2n+4. Exact structural restriction, not proof of full conjecture. Next seek global defect inequalities or another useful exact reduction.

17:33 UTC: [Two-defect exclusion](notes/two-defect-exclusion.md), D≥2n+3. Strengthened C1 shielding capacity to at most one missed endpoint, then excluded one overlap plus one C1, two C1, and lone C0,Z0 without overlaps; all-tight cases already excluded. Entire arguments apply to arbitrary n under minimal-counterexample assumption. Now seek general charging inequalities rather than merely continuing integer defect thresholds.

17:38 UTC: [Universal shield invariant](notes/universal-shield-bound.md): for any line S≤δ=2−C+Z, independent of slope/board size n≥5. Boundary-run obligations inject to shields when no perimeter overlap, implying D≥2n+4 for no-overlap hypothetical counterexamples regardless of defect structure. General overlaps remain unresolved; pursuing higher-level structural arguments, not mere finite case sweeps.

17:40 UTC: Improved global charge capacity by grouping inward obligations by required boundary endpoint and slope sign, choosing common coverer. R≤ΣS+2Ω, hence **D+6m≥8(n−1)** for generic central-crossing covers n≥5. Consequently D≥2n+4 for our hypothetical smallest counterexample even with arbitrary perimeter overlaps. This supersedes individual low-defect cases 0..3. No unrestricted solution; next new routes include structured sign-CNF/lattice-free chamber and optimization of general geometric constraints.

17:45 UTC: Investigated alternate arrangement-complement approach; grid vertices in each convex face form isometric Manhattan trees (≤4 leaves) with disjoint monotone component spans. No sufficient face count bound yet. Sign-family central-window lemma forces at least two lines of each slope sign and quantified mandatory level coverage. See notes/arrangement-and-sign-families.md.

18:02 UTC: Exact hereditary replacement packing cuts for smaller subboards, diagonal interval run DP separator, bounded-e normal form: pure selected levels differ from simple parity central windows at ≤4e+14 levels. Arbitrary deletion of one pure adjacent band + diagonal-coordinate compression covers a smaller diamond; width≤3 exceptional traces always remain transversal, while explicit width4+ distortion witness shows why general preservation needs proof. [Details](notes/replacement-and-compression.md). Tested published n19 relaxed path cover as actual-line neighborhood; exact weighted certificate rejects closest 100 and 200 candidates per slot (at least7/2 holes respectively), no full exclusion. New local charge-flow inequalities give independently integer-verified LP dual improvements n10 6.835→7.0997 (ceil7→8), n16 11.235→11.4688 (ceil unchanged12); known n−1 small bounds stronger. No new unrestricted answer, focus on structural compression / global proof and useful theorem generalization.

18:07 UTC: **Growing-defect theorem** [proof](notes/growing-defect-compression.md): N=n−1≤62e²+701e+1771 for defect e=D−2n in a generic smallest counterexample. Use per-parity cover windows near balanced pure counts, two adjacent cross-sections outside opposite projections to replace any central exception by pure bands (min-D extremal), force all residual cells into four O(e) patches. Compress larger pure family's central band; matching exceptions translate, opposite exceptions' two separated clusters retain all strict rational pair slope inequalities. Contradiction above quadratic threshold; e grows Ω(√n). Ordinary proof only, no unrestricted solve. This is the first n-growing defect restriction of our campaign.

18:08 UTC: Sharpened compression constants from per-parity count bookkeeping: **n−1≤20e²+229e+583**, e=D−2n. Proof audited independently by helper. All prior ordinary restrictions still valid. This genuinely bounds n by a quadratic in defect, not just isolated cases.
