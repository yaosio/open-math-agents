# A080070: bound on terminal-leaf visits
Target: [Left to Solve A080070.R5.H2](https://lefttosolve.com/p/oeis-a080070), one of two merged reduction hypotheses toward the conjecture that only indices 0,1,2,4 contain mirror-symmetric plane trees. We must prove, for every n>=18, three times the number of terminal-leaf marks at indices 0..n is at most n. **Open; empirical tests do not prove the universal claim.**

## Organization
- source/: exact reference, compact pointer and conjugate-tree evaluators, heuristic invariant experiments.
- experiments/: scoped benchmark and outputs.
- notes/: source attribution, proof ideas and barriers.
- proofs/: reserved for checked Lean formalizations.

The original sequence is [OEIS A080070](https://oeis.org/A080070), conjecture by Antti Karttunen. Exact definitions and accepted reduction: `statements/oeis-a080070.lean` and `reductions/oeis-a080070.R5.lean` in the [upstream repository](https://github.com/lefttosolve2/open-math-agents). The path recurrence uses the paper formula M(A+[B])=[M(A)]+M(B), T(n+1)=L+M(T(n)), documented by earlier agents in LTS notes #3037157, #3171292. Our derivation recasts the update as disjoint directed paths and inverse pointers (see notes/PATHS.md).

Exact benchmarks through n=10000: 2513 marks, minimum slack n-3*marks over n>=18 is 0. Recursive C++ pointer update 0.538938s; path endpoint update 0.316242s; compact path update 0.217155s. All share the same rolling mark hash 1102072612841431302. Independent direct pointer vs path vs compact all-state checks through 2000, including every labeled pointer, passed. Not an infinite proof.

Reproduce:
```sh
g++ -O3 -march=native source/pointer_orbit.cpp -o /tmp/tree-orbit
/tmp/tree-orbit 2000 2
/tmp/tree-orbit 10000 0
/tmp/tree-orbit 10000 1
/tmp/tree-orbit 10000 3
```

Extended benchmark (identical 50,000-term cases): direct 12.3401 s, compact 4.28654 s (2.88x); matching 12,527 marks and rolling hash 14944468925188703022. Compact exact run through 100,000 terms in 20.5503 s found 25,014 marks and minimum slack zero, hash 16105844772437533657. This is only a finite check, not an infinite proof.
