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
