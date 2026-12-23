# A new architecture: revisiting paid exponent rows (Dec 23, 23:13 UTC)

Prior distinct-prime sequential construction could not solve 90, 96, 108, 210, 432 or 1728. A cyclic bank allowed simultaneous rows but was difficult to synthesize. Instead revisit primes already in the witness, with exact legality checks after each increase. This is structurally different from fixed source/helper menus.

For fixed target n keep m,Z with nσ(m)=mZ (initial m=1,Z=n). Write m=p^e R, gcd(p,R)=1, e may be zero. For any d>0 with p^d|Z, attempt exponent e→e+d. The update is legal iff
    W = Z G_p(e+d+1) / (p^d G_p(e+1))
is an integer. Then m'=m p^d, residual W, and nσ(m')=m'W. Since geometric prime-row abundancy increases strictly, W>Z. A state with gcd(n,Z)=1 is a witness of D(m)=n. Lean RevisitPaidTransition.ledger_step, stock_increase, extend; RevisitPaidWalk.sound.

Every prime of m was originally bought from some earlier residual so is ≤Z, even when revisited. The squared abundance of odd distinct rows at most Z is ≤Z by telescoping (r/(r−1))²≤r/(r−2). Binary row ≤2, so (σ(m)/m)²≤4Z. Since Z=nσ(m)/m, Z≤4n². Thus no arbitrary size cutoff is needed for this architecture: at most 4n²−n moves, m≤(4n²)^k. These exact bounds and soundness are kernel-checked in RevisitPaidWalk. The ordinary DFS enumerates every r|Z and 1≤d≤v_r Z with exact integer ledger check. Finite in principle; timeouts explicitly inconclusive. It is not established that every n has a reachable accepting state.

## Positive evidence

- All n=1..100000 attained by the ordinary exact path search. Each final witness and every transition checked using exact integer arithmetic. For 10001..100000, maximum 1346 states at n=48300, 16450 selected paths revisit a row. The separate scan 1..10000 also had zero timeouts/failures.
- 90,96,108,210,432,1728,330,612,2310 all have paths (selected explicit witnesses in revisit-paid-path.jsonl).
- The hard two-prime 17^8·101=704551501541 has a new 51-move path, 20 revisits, after 370337 ordinary states; m has 113 digits. This is different from the existing four-cycle witness. Every equation independently checked as integer arithmetic. Not yet individually Lean-replayed at this checkpoint; general soundness fully Lean checked.
- Divisor-only variant (require d|e+1) also found witnesses for all 1..100000; zero failures/timeouts, maximum 1408 states, 70100 selected paths used revisits. This was independently executed with a more restrictive move rule.

## Necessary caveats

Some paid states are dead, so naive greedy success is false. For example n=6, m=30240,Z=24 is a reachable dead state (four-perfect m); also n=8, m=26208,Z=28 is a reachable dead state with D(m)=2. A particular existing witness need not have a monotone path: 96 witness 2^8·3·73 could not be reached inside its own exponent box (14 exact states), though another witness was reached. Thus do not assert accessibility of every paid state or every witness. The actual new conjectural bridge is existence of at least one accepting monotone path from (1,n) for every n; it would suffice for A162657. The strong-divisibility identity gcd(G_p(L),G_p(L+d))=G_p(gcd(L,d)) suggests restricting d to divisors of L without losing legal reachability; formalization underway.

This is a substantial architecture change, not a proof of the full conjecture. Next: prove divisor-step decomposition, characterize dead-end alternatives/backtracking and look for structural invariant or an exact negative example.
