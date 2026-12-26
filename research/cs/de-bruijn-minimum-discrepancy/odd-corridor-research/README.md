# Arbitrary odd-alphabet voltage-correction corridor

**Kernel-verified theorem:** GenericCorridorResult.corridor_exists.
For every odd alphabet Q>=5 and every order N=(Q-2)(r+3)+2
(r>=0), there are Q distinct free increment-register orbits in a
chain of Q-1 joins. All intermediate star depths can be chosen
to reconcile arbitrary endpoint depths with a common anchor.
Only the standard three Lean axioms; no finite enumeration of
alphabet sizes or order.

Let K=Q-1, a=(Q+1)/2 in Fin Q, so a+a=1. Let m=Q-2.
Use Z=0^r, B=Z00a, A=00B, D=Za(-a)a,
C=B(-a)a=00D, E=D(-a)a. The m-block necklaces begin
A B^(m-1), then C D^j B^(m-1-j) for j=0..m-1,
and finish E D^(m-1). Each edge admits both voltages a and -a
via the same local zero-pair edit identities and cyclic rotation.
The number of nonzero differences strictly increases by two per
edge, proving distinctness. All blocks have sum a. The m
block prefix sums give the symbols -a,-2a,...,-ma; a zero prefix
also exists, so the only potentially missing symbol is a.
The first and (K-2)nd block endpoints provide a-1 and a+1 in that
order, proving free status. Each necklace sums to -1 modulo Q
and therefore represents an actual register orbit.

For K independent opposite-voltages ±a, the possible total
depth changes are -K*a+j (0<=j<=K): all Q residues, since 2a=1.
The proof constructs the depth assignments directly and translates
each pair of head-edit witnesses to certify exact reservoir contacts.
The computational script independently checks the pattern for
Q=5,7,9,11,13,15 and r=0..4, but the Lean proof is genuinely
parametric in both alphabet and order.

This generalizes the five-letter correction gadget from the previous
checkpoint; it does not solve H4. It supplies a local connector for
any two compatible-anchor components that can reach the two ends
through unused free paths. Finding a global terminal system and
proving such access paths are still open. In particular, the theorem
does not claim that every forced orbit has a direct contact into the
corridor, or that its vertices can be re-used freely after commitment.
