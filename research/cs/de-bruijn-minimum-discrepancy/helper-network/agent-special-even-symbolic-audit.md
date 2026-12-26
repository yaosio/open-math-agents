# Independent audit of all-even square QF-LIA safety

**Result: PASS**, within the local square construction and the stated donor/full-support hypotheses. This is not a Lean theorem, not a complete global orbit integration proof, and not an exact proof-log check of Z3 itself. The original arithmetic obligations were checked by the originating agent; this audit rederives their scope/encoding, checks concrete formula correspondence independently, and replays selected unbounded arithmetic queries without duplicating the full 288-query run.

## Unbounded decomposition and counts

At every translate q there are two sequential tag permutations: i toggles bit2 according to v=tag mod2, then j toggles bit1 according to u=post-i tag//2. The signed donor transfer is +e_(q+m−1)−e_(q+2m−1) at i or +e_(q+m−1)−e_(q+1) at j, for unedited→edited; opposite sign otherwise. Each repeated block 1000 or 0001 is one transposition. Starting outside its active pair gives zero transfers, otherwise the sign alternates from its block start. Its end tag is controlled by its block length parity. The m−4 block has parity m; the final even block has m even; the odd trailing repeated block m−2 is odd. The remaining blocks have length1. Thus the symbolic block starts, current offset parity, tag and side partition all q in all four rounds for any allowed m. The round-start four-cycle plus invertible tag maps gives all 8K segments once, provided the four input F-orbits really are full and disjoint (separate local orientation lemma).

Every absolute train term has u+s between −1 and 4m−2, because u∈[0,K), s∈{m−1,K−1,1} with K=2m (or −1 in the fast normalization). The cyclic membership set is the union of intervals [h+nK,h+l+nK) over integer n. For h∈[0,K), l=1 or 2≤l≤K−2, n≤−2 has upper endpoint at most −3 (below −1) and n≥2 starts at least 2K (above 4m−2). Thus only n=−1,0,1 contribute. Intersection length CNT=max(0,min(U,B)−max(L,A)); alternating sign over a consecutive intersection gives zero for even count and sign determined by its first u−L otherwise. This proves CA and CC exactly for unbounded m, not from finite observations.

The simplified CA rewrite is ordinary alternating-prefix subtraction: CA(L,U,s)=(-1)^L[CA(0,U,s)−CA(0,L,s)]. A single-term train reduces to IN. Across the full even cycle CA(0,K,s) depends only on length parity and, when odd, the sign (-1)^(h−s): reduction modulo even K preserves parity. Thus the fast case34 replacement checks the identical arithmetic property.

## Mandatory positions and safety

There are precisely K−1 selected distinct positions: head, leading 0, first two donors, retained third donor after j, and one of each other positive ordinary symbol (5+K−6). None are duplicated, and every original tag supplies all of them under the hypotheses. Side0 at q comprises phase0, phase1, cuts from phase2 through i inclusive, and cuts after j in previous translate q−1. Side1 contains cuts i+1 through j. In each class the allowed shift options for mandatory positions contain their exact rotated letters. For unknown positions {unshifted, shifted} is a conservative relaxation. No order dependence of those choices is presumed.

For a cyclic interval of length l<K, two consecutive possible symbols both belong to the interval iff the first belongs to its cyclic prefix of length l−1. The ordinary support positions are precisely 1…a except donor beta (counted separately), so CC minus one IN gives exactly the number forced in. Singleton possible equality is at most the sum of inclusion of its possible symbols (distinct modulo K); subtracting this count from K−1 is a lower bound on actual non-h letters. Consequently z_h ≤ that cap implies z_h+actual_h ≤ N. All interval lower bounds follow from mandatory guaranteed inclusion, and upper bounds follow by complement since total histogram mass N+K and complements of 2..K−2 have the same allowed size. Additional letters cannot break these inequalities.

Query domains in both raw and fast code use only m≥6 for even or m≥7 for odd, parity, q block range/offset parity, h range and (for intervals) l range. No upper bound on m or word length. The simplification uses correct concrete q parity derived from lo and off. The unbounded proof is a finite reduction to integer arithmetic, not a Lean kernel certificate.

## Independent concrete and unbounded controls

The script agent_special_even_symbolic_audit.py constructs actual full F-orbits and swaps at real donor positions in shuffled tails, follows actual legal successors with actual head/appended-letter transfer, and compares every real state to its assigned symbolic side (including previous-translate wrap). It parses the generated arithmetic expressions as data and evaluates CA/CC independently by direct modular sums, comparing both original and fast terms with actual buffer counts. It independently expands the mandatory options and checks actual prescribed positions against them.

| K | Actual N | Donor cuts | Segments | Arithmetic count comparisons | Mandatory option comparisons |
|---:|---:|---|---:|---:|---:|
|12|16|3,4|96|4608|11520|
|14|18|6,14|112|6272|15680|
|16|20|2,10|128|8192|20480|
|18|22|6,8|144|10368|25920|

All pass; aggregate 29,440 count-expression and 73,600 mandatory option comparisons. Independent selected unbounded solver replays first establish the domain SAT, then check the negated interval claim: even case0 UNSAT, even case16 UNSAT, odd case0 UNSAT, odd case34 FAST UNSAT. These checks do not impose an upper bound on m.

Remaining global restrictions (e.g. overlap of external V/E in insufficiently rich languages) are not discharged by this safety proof. Exact orientation and external connectivity are separate obligations.

Files: agent_special_even_symbolic_audit.py and agent-special-even-symbolic-audit.log.
