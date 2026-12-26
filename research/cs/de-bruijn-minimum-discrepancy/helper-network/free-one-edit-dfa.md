# Exact regular-language count of isolated nonfree words

A word over Z/KZ is free if every absent a has an a−1 before an a+1. Because freeness is F-invariant for the incrementing register F, and F transports a single-position substitution to a single-position substitution, an isolated nonfree F-orbit is exactly an orbit of words admitting no ≤1 substitutions to free. This count measures a structural difficulty of the current reservoir architecture, not the conjecture itself.

## Small exact automaton

For any processed prefix maintain masks S=present, Q=present or already witnessed. Appending x inserts x in S and Q, and if x−2 was already in S, inserts x−1 in Q. Free iff Q is full. Both masks monotonically increase; this transition is monotone under componentwise inclusion.

Maintain the original prefix state s plus the maximal antichain E of states attainable with ≤1 substitution. On input x, update the old edited states by x, and add states reached from s by every possible replacement letter. Keep maximal states only: any continuation accepted from a dominated state is accepted from its dominator. If at least one edited state is free, accept forever since appending letters cannot destroy witnesses or absence conditions. Otherwise recurse. The nonaccepting automaton is exact. No actual length-N words need be enumerated. In `free_one_edit_dfa.py`, build took 0.022s for K6 (461 states, 2766 edges), 0.24s K7 (2396 states), and 2.18s K8 (12566 states). Compute counts of rejected words with integer transfer-matrix DP; reject = isolated nonfree. State and transition counts exact; benchmark is local Python.

## Monotone graph and exact rational generating function

Order original states by inclusion. Order antichains E by inclusion of their downward closures. Under each letter transition both increase (every old edited state t is extended to a greater state, perhaps then dominated). Thus the nonaccepting DFA is a DAG apart from self-loops. If there are l loops at a state, its generating function is `(1+t*sum(nonloop edge multiplicity * child function))/(1-l*t)`; transitions to accepting sink contribute zero. This recurrence counts exact finite strings at every length, not only samples. `free_one_edit_generating.py` computes reduced rational functions using integer polynomials and linear-factor denominator cancellation; K6 ~.005s, K8 ~.33s after automaton build. Sympy cross-checks K5–7 agree.

For K6 the output is

    G(t) = (1 + 12 t^2 + 64 t^3 − 264 t^4 + 96 t^5 + 576 t^6 − 576 t^7)/(1−2t)^3.

Partial fractions, or multiplying by (1−2t)^3 and comparing coefficients, proves for every N≥5 the exact number of raw isolated words:

    I_raw(6,N) = 3 N (N+2) 2^(N−1).

The small N1..4 counts are 6,36,216,648. Independent small orbit enumeration `k6_isolated_classification.py` corroborates these counts, including non-binary isolated widths; isolated width<=2 is not an exhaustive description.

## Convert to orbit count for K6

Let an F-orbit have period r<KN. Put d=gcd(N,r), m=N/d. Repeating F^r N/d times is translation by r/d, so K divides r/d. Since r divides KN and gcd(r/d,m)=1, r/d=K and gcd(K,m)=1. Thus r=Kd, m>1. Bézout gives F^d(w)=w+q with mq=1 mod K; consequently w consists of m length-d blocks translated successively by q. The support contains at least min(K,m) letters, from even one coordinate across all blocks (q is a unit). For K6, proper m coprime to6 is either 5 or ≥7. If m≥7, the word is already surjective and free. If m=5, N≥5 and support≥5; N>5 permits replacing any surplus occurrence by the missing letter to get surjective, so it is not isolated. At N=5,d=1, q=5 and w=(a,a−1,a−2,a−3,a−4), which is free because the only missing letter a+1 has predecessor a before its successor a+2. Therefore **all isolated K6 orbits have full period 6N**, and exact orbit count for N≥5 is

    I_orbit(6,N) = (N+2) 2^(N−2).

For instance N6 gives128 isolated orbits. Canonical binary source tails supply about 2^(N−1) of them, so solving that entire chart is a substantial structural achievement but does not settle all isolated orbits, much less all nonfree states. The exact formula is a better measure of the actual hard family size.

## Arbitrary K: no large branching loop alphabet

For K≥5, if a nonaccepting state had self-loop alphabet B with |B|≥K−3, its complement M has ≤3 symbols. Let R list B once. If M has no adjacent symbols on the cycle, RR is free: predecessor of any absent a occurs in the first copy, successor in the second. Otherwise the induced cycle graph on ≤3 missing vertices is an edge or path of length 2 (not triangle), so one m∈M hits every missing-missing edge. In RRR replace one symbol in the middle copy by m. All B symbols remain available, and the still-missing set M\{m} is independent; each required witness uses the first/last copies around the new middle m or one B from each. The edited suffix is free on its own, and adding a prefix retains this property. This contradicts all R letters being self-loops of a nonaccepting state. Hence every nonaccepting loop alphabet has ≤K−4 letters. Because the DAG has only finitely many states for fixed K, its loops contribute at most `poly(N)*(K−4)^N` isolated raw words. Conversely every word over a contiguous K−4 alphabet interval is isolated by the previous missing-triple argument. Thus exponential growth base exactly K−4 (for K≥5), not K. This gives a general exact finite-state characterization suitable for further structural decomposition, with no length search. The polynomial degree may be improved; K5–8 exact generating functions empirically have max-loop denominator exponent3, not claimed in general.

## Status

Ordinary exact combinatorial argument and integer arithmetic automaton; not Lean formalized. Source and logs retained. This is a reusable language-count tool and does not assert the de Bruijn conjecture or global attachment for isolated states.
