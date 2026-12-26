# Widened K6 insertion square: cubic residual of canonical binary sources

Ordinary theorem, with exact finite regular-language orbit-collision certificate. This construction covers almost all canonical binary source x in the K6 register framework with a connected **local** safe subsystem and uniform free exit. The exits are not all globally connected here, so this is not a full K6 discrepancy proof.

## 1. Canonical decomposition and monotone insertion

Every canonical x=(1,T0), T0 binary containing zero, that has at least three occurrences of1 after its first0 has a unique decomposition

    x = (1, 1^m, 0, 0^n, 1, T),    m,n>=0,
    T = 0* 1 0* 1 [01]*.

Here m counts initial tail 1s before the first0; n counts additional zeros before the first subsequent1. Retain the displayed head, the displayed original0/1, and the first two ones of T as the five-letter base skeleton. All other letters are common insertions. Pair y=(3,1^m,0,0^n,1,T). Square tags are

    W_uv = (2, 1^m, (4 if u else 0), 0^n, (5 if v else 1), T),
    u,v in {0,1}.

Use the switch table from `sparse-square-k6-sole0-disjoint.py` at variable cut positions i=1+m and j=i+1+n, measured from the start of each q-translated register phase. The x/y marked pair swaps and compatible x/W00 joins remain at qN for q=0,3. The exact N=5 base certificate already establishes single-cycle recurrence and interval safety. Inserting common positions stretches only ordinary register edges (also before and between the two square marks); each expanded cut reduces to a base cut with the same constant segment buffer and extra actual symbols. Every safety lower bound remains valid and every upper bound increases by at least as much as the added actual count can increase. The argument of `k6-insertion-square-final-overlap.md` applies unchanged. In particular the q-specific switch decisions are independent of the lengths of the inserted runs.

At phase i of tag01 the word is `(0,0^n,5,T,3,2^m)` with the base star-contact buffer. Its head edit0→3 provides the free star orbit

    V  = (3,0^n,5,T,3,2^m).

Replace the first T-one by4, obtaining T1=0*4 0*1[01]*; then edit first3→2, then the shifted original head3 (just before final 2^m)→0. The three remaining stages are

    V1 = (3,0^n,5,T1,3,2^m),
    V2 = (2,0^n,5,T1,3,2^m),
    H  = (2,0^n,5,T1,0,2^m).

The previous star buffers remain anchor3/depth4,1,0 and then uniform H, since edit differences are unchanged. Every old free witness is retained, including the second T-one after replacing its first1, and the final H witness for missing3 (head2 before inserted4). Exact common translations at these edits remain +2,+3,+2. The rotated edit positions are now computed from m,n and T rather than fixed base indices. Thus the same finite certificate describes an arbitrary insertion instance of 10KN states.

## 2. Exact all-length cross-source and stage disjointness

The standalone `k6-insertion-both-prefix-nfa.py` checks all ten stage languages including H against each other and the ordinary binary-marker chart. Stage parametrizations are injective: the first0/second1 or exotic edited markers uniquely identify m,n, the first two T-one markers decode T/T1, and the terminal 3/0 followed by 2^m recovers the shifted prefix; the final0 marker in H can be a nondeterministic transition from the binary-tail loop, but the requirement that only 2s follow it makes its successful position unique. The script's exact NFA product enumerates bounded marker-stage interleavings, not raw tails or lengths. It tests all common translations and all nontrivial twisted cuts, excluding only literal same-language identity and the intended ordinary x/y/W00 source matches.

Result: **1,694 exact comparisons, zero unintended collisions at any length.** In particular every local orbit has full F period 6N and all distinct source instances have disjoint auxiliary orbit sets. Ordinary x/y/W00 canonical disjointness is established separately in `k6-binary-direct-coverage.md`. The old zero-prefix variant is a subset m=0, not a second construction to be overlaid.

Independent sample replay `k6-insertion-both-prefix-verify.py` checks all ten orbit cycles, full interval safety, recurrence, free witnesses, and fixed star colors directly. 35 random valid triples (m,n,T) at N=5,6,7,10,20,50 passed, with no sampled cross-source overlap. These are sanity checks only; the all-order proof is the deterministic insertion/subdivision and exact stage-language separation.

## 3. Residual source count

Let L=N−1. The canonical binary source tail is a binary word containing0. Its residual after the widened square is exactly the family with at most two 1s following its first0. For each first-zero position, the preceding prefix is forced to be all1; write r for the suffix length after that zero. The number of residual tails is

    Σ_(r=0)^(L−1) Σ_(j=0)^2 binom(r,j)
      = L + binom(L,2) + binom(L,3).

Thus local safe attachment now covers 2^L−1 minus this cubic count. This is far smaller than the previous residual bounded-minority count O(N^49). It does not assert that the uniform free exits of the exponentially many distinct local gadgets are already mutually connected; that global routing is still required.

## 4. Exact comparisons against remaining direct-star seed policy

The remaining direct-star sources are those with at most2 ones after first0 (and all-zero T0 has no direct route). The script also constructs their regular seed languages according to the earlier penultimate-zero/earliest-one policy: (a) donor1 before the first0, with bounded subsequent ones and at least two zeros; (b) sole0 source with at least two initial ones, donor last preceding1; (c) donor0 in the unique-one-before-zero extreme; (d) donor0 after zero-start with ≤2 ones. The comparison conservatively includes small-length forms outside N≥5, but no omitted residual direct seed.

**2,268 exact comparisons, seven hits**. Six all come from the old, narrow W10 overlap, no new widened prefix:

* W10=(2,1^m,4,0^n,1,T) can match a direct donor1 seed of type (a) only with m=n=0, at zero cut/translation. The relevant old direct source is w'=(2,1,1,T), where T=1^k 0 S, S contains ≤2 ones and ≥1 zero, and k+ones(S)≥2. Equivalently its tail is 1^(k+2)0S, with ≥2 zeros and at least two leading ones. These can be redirected from earliest-one donor to a penultimate-zero donor, subject to consistency of the revised policy. The script does not silently merge their incompatible old constant star with the nonconstant W10 buffer.
* V1 vs type (b) with exactly one1 after the sole0, cut translation3. The cut head must be the unique5. In V1=(3,0^n,5,0^r,4,0^s,1,B,3,2^m), r or s>0 would translate a zero into forbidden3; a nonempty B maps either to forbidden3 (0) or duplicate4 (1); m>0 maps a2 to forbidden5; n>0 produces another4 in shifted prefix. Hence m=n=r=s=0 and B empty. The only actual word is V1=(3,5,4,1,3), N=5, cut1 translate3 gives (2,1,4,0,1). This is the same already known N5 overlap, not a new issue at large lengths.

Therefore no additional residual direct-star incompatibility is introduced by the arbitrary leading 1-run and interposed 0-run. Redirecting the original W10-conflicting policy class and handling the finite N5 collision are separate tasks; the all-length widened local subsystem itself is sound.
