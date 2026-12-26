# All-even K>=12 parametric sole-zero square: exact symbolic safety proof

This note concerns **local** squares, not complete de Bruijn coverage. It extends the explicit K6/K8 square switch tables to every even K>=12. The complete argument reduces safety to 288 exact unbounded Presburger checks; no maximum alphabet or word length is assumed. The SMT-LIB files contain standalone counterexample queries over integer arithmetic. They are not Lean kernel proofs.

## Parameters and square

Write K=2m, m>=6; a=K-5, A=a+2, C=a+3=K-2, D=a+4; donor β=m-2. Input X=(a,0,T) with T over 1,...,a containing every ordinary symbol and at least three β. Define Y=(A,0,T), W00=(a+1,0,T). Choose the first two β positions i<j, i>=2. W10 edits position i to C, W01 edits j to0, W11 does both. A third β remains after j; one occurrence of every other positive ordinary symbol is retained.

W tags have unique head a+1, second0, full B={0,...,a} support, at most one C, and missing A,D. Their all-order orientation/disjointness lemma is proved by direct forbidden-letter arguments, and X/Y jointly disjoint as well (see parent communication and appendix below). No enumeration of T or support masks is needed.

## Fixed q-dependent switches

For each q=0,...,K-1 exchange outgoing successors of W0v/W1v at F^(qN+i) when the first two table bits (v=0,1) say1, and exchange Wu0/Wu1 at F^(qN+j) when the latter two bits (u=0,1) say1. These are equal-tail contacts, hence legal appended-letter transitions.

For m even:

    q=0:          1010
    q=1:          1100
    q=2..m-3:     1000
    q=m-2:        1001
    q=m-1:        1011
    q=m..2m-1:    0001

For m odd:

    q=0:          1010
    q=1:          1101
    q=2..m-3:     1000
    q=m-2:        1001
    q=m-1:        1010
    q=m..2m-3:    0001
    q=2m-2:       0100
    q=2m-1:       0001

Use four tags t=0,1,2,3 for W00,W01,W10,W11. A selected i switch toggles bit2, a j switch bit1. A complete q-step is the composition of its two selected tag switches, each a permutation. The induced permutation over all q has q0 tag sequence (0,2,1,3) when m even and (0,1,2,3) when m odd, returning to0; direct symbolic block composition proves this using only parity of repeated single-transposition blocks. Consequently traversing from (q,t,side)=(0,0,0) visits every one of the 8K segments exactly once. Since each of the four F-orbits is full length, this is a single cycle through all 4KN square states.

## Reservoir formulas

Start with uniform buffer ones at (0,0,0). At translate q each i swap in direction W0v→W1v changes the buffer by

    e_(q+m-1) - e_(q+2m-1),

and each j swap in direction Wu0→Wu1 changes it by

    e_(q+m-1) - e_(q+1),

all indices modulo K. Reverse swaps negate the transfer. Ordinary F edges leave the buffer constant. Every transfer preserves total mass K.

On a repeated block 1000 or 0001, only one tag pair toggles. For a starting tag outside that pair the cumulative transfer is zero; otherwise signs alternate by parity of q-L across the block [L,U). For a fixed block, its two transfers are explicit (or zero). Thus every reservoir is the uniform vector plus a finite signed sum of alternating coordinate trains over intervals [L,U), where L,U,shift are linear in m and current q. To get the reservoir preceding the i mark at a given round/block/q, sum all preceding full blocks (including prior rounds), then the partial current block [L,q). For the reservoir preceding j add its selected i transfer. The tag at current q depends only on the block start tag and parity q-L.

Let I be cyclic interval starting at h of length l. Let Cnt(L,U,A,B)=max(0,min(U,B)-max(L,A)). Let Alt(L,U,A,B) equal 0 for even Cnt, else +1 or -1 according as max(L,A)-L is even or odd. For a transfer train e_(u+s) with sign (-1)^(u-L), its contribution to I is

    CA(m,L,U,s,h,l) =
        sum over n=-1,0,1 of
        Alt(L,U,h+n*2m-s,h+l+n*2m-s).

The corresponding unsigned count CC uses Cnt in place of Alt. The three interval copies suffice because all train positions u+s lie between -1 and 4m-2 and h is normalized to [0,2m). Formulae in agent_even_square_symbolic.py are exactly these linear intersection operations and mod2 parity. The interval deviation z(I)-l is the signed sum of these CA terms for previous transfers. Separate round/block/offset-parity/side cases give 64 cases for even m and80 for odd m. The closure expression sums every full block across four rounds; exact integer verification proves zero deviation for every singleton h. Separate exact queries prove W00 uniform at q=1 when m even and q=m when m odd, and W11 at phase1 has star surplus C/deficit0 in both.

Independent evaluator agent_even_formula_expression_check.py checked every interval-expression singleton against direct segment tracing for each even K12..42; singleton equality implies equality for arbitrary intervals. This is a supplementary implementation cross-check, not the all-order justification for the formula.

## Safety using mandatory positions, not unbounded support automata

Select K-1 mandatory positions: the fixed head, leading0, first/second donor occurrences, retained third β after j, and one occurrence each other positive ordinary symbol. For a given tag the first five letters are explicit. At q cuts:

- phase0: all mandatory letters unshifted;
- phase1: only head shifted;
- before i (phase2..i): head and leading0 shifted, both donors and retained β unshifted;
- between i and j: head, leading0 and first donor shifted, second donor and retained β unshifted;
- after j in previous translate: first four shifted, retained β unknown side.

For the other ordinary letters allow either shifted/unshifted except at phases0/1. Ignoring correlations is conservative. In after-j case use common translate q-1. The before-i segment encompasses phases0/1/before-i and after-j previous translate, while the before-j segment is only the between case.

For interval I, a mandatory position contributes at least1 if every possible letter in its allowed shift set belongs to I. Count first five directly with CC indicator tests. The remaining distinct ordinary letters are s=1,...,a except β. For one possible shift d count CC(m,1,a+1,q+d,h,l) minus the β indicator. For both shifts d,d+1, both possible letters lie in I iff the first lies in the cyclic prefix of I of length l-1 (l<K), so use the same count with l-1 instead. Thus all mandatory interval-count minima are closed integer-linear expressions, no enumeration of the unbounded set of ordinary support obligations.

For singleton h, the maximum number of mandatory positions that could equal h is the sum of their possible membership indicators (two shift choices are distinct modulo K). The cap z(h)<=number of mandatory positions guaranteed unequal h is sufficient. The ordinary part is again CC over range 1,...,a except β for each possible shift using length1. This supplies exact conservative singleton caps.

The complete safety proof is then finite Presburger verification that:

- z(h)>=0 and z(h)<=mandatory singleton cap for all h;
- mandatory interval count + z(I)-l >=0 for all cyclic starts h and lengths 2<=l<=K-2.

Since z total mass K, upper interval bounds follow by complements. Additional actual letters beyond the K-1 mandatory positions only increase lower interval counts, and cap/upper inequalities allow the same increase in total length as the added positions.

## Reproducible exact arithmetic obligations

agent-even-square-parity0.smt2 and agent-even-square-parity1.smt2 are standard SMT-LIB QF_LIA files (with mod2 only). The obligations quantify counterexample variables m,q,h,l without upper bounds on m, and use only linear integer coefficients. All expected answers are UNSAT. The Python wrapper calls system libz3 directly, requiring no extra package. Each file includes closure, singleton/interval checks, and two contact-color checks (131 and163 queries).

The equivalent faster form replaces an alternating train CA(L,U,s) by (-1)^L [CA(0,U,s)-CA(0,L,s)], then collects equal endpoints. Full-length alternating trains reduce to parity of l and h-s, and length-one trains to membership indicators. These identities are elementary finite alternating-sum equalities. The simplified verifier handles slower individual solver queries without weakening hypotheses. Neither verifier uses an upper cutoff on m. The exact solver results, and any timeout requiring separate replay, are in the associated logs.

## Local orientation appendix

Every W tag has unique head a+1 and second0, full B, at most one C, no A or D. A cut with head C sends the original leading0 (in its prefix) to forbidden D. If cut head h in B and h<=a-2, missing A forces h+1 into prefix, missing D forces h+2 into suffix; both then map to C, exceeding its capacity one. If h=a-1, the original head a+1 lies in prefix and maps D. If h=a, translation +1 means the required second0 would need raw next D (absent), or at wrapping would be original head shifted+2=C, not0. Only the original head a+1 cut0 remains. Thus all W are uniquely oriented; tag and original T are recoverable from unique C and/or second0 edits.

X/Y cannot map to a W chart: h<=a-2 same duplicate-C argument, h=a-1 requires nonwrapped next C (absent), while wrapped Y head maps to0 but then the whole prefix shifts+3 and cannot supply target ordinary1 (its preimage C is absent). h=a requires nonwrapped next D absent; wrapped X/Y heads map A or D, not0. The possible Y head A cut0 translates leading0 to forbidden D. The ordinary X/Y uniqueness proof needs only full B and a duplicated a in X (guaranteed here by T containing a). Consequently all six local orbit families are full-period and pairwise disjoint across arbitrary T. External V/E are not automatically disjoint; agent-even-rich-solezero-exit.md gives a symbolic sufficient abundance restriction, and unrestricted K10/12 exit checks pass but K14+ have real collisions.

## Verified result

All 128 even-m safety inequalities returned UNSAT. In the 160 odd-m safety inequalities, 159 returned UNSAT in the original form and one (case34, interval) timed out with a 10-second query limit. The algebraically equivalent simplified case34 returned UNSAT (both singleton and interval); the simplified remainder cases40..79 independently returned UNSAT on all 80 obligations. Closure and designated contact queries returned UNSAT in both parity branches. There were no satisfiable counterexample queries. This completes all 288 safety obligations over unbounded m.

Replay logs: agent-even-square-symbolic.log (original run), agent-even-symbolic-fast34.log (resolved timeout), agent-even-symbolic-fast.log (simplified remainder), agent-even-symbolic-contacts.log (designated contacts), agent-even-expression-check.log (implementation cross-check). The standalone simplified case34 formulas are also exported in agent-even-square-parity1-fast34.smt2, so independent replay need not wait on the slower equivalent original query.
