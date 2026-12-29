# Shared-power path cuts and exact SAT diagnostics

## General discrepancy segment lemma

Let two graphs R,G agree on all views and suppose a witnessed R-walk of
length k from s to t has no G-walk of that length. Call a length *shared*
if R^length=G^length as binary relations. If a contiguous R subwalk from
position a to b has a shared prefix length a and a shared suffix length
k-b, then there is no G-walk of length b-a between those two vertices:
otherwise concatenate a G version of the R prefix, the G subwalk, and a
G version of the R suffix to contradict the target mismatch.

For any view S containing b-a, agreement forces some other length from S
between the endpoints in G. If that other length is already shared, it
also exists in R. In particular if S has just one other length, it is
forced. This gives exact local necessary conditions on a positive witness
without adding all of the surrounding path compositions to the SAT search.

For Francis's V={{2},{1,2},{2,5}}, k=9, set H=R²=G². The equalities
R union H = G union H and R H² union H = G H² union H can be multiplied
by H^t on the right. An odd segment of length l=2t+1 starting at an even
position of the R witness must disagree in G, because its prefix and
suffix lengths are both even. Consequently:

- The segment endpoints belong to H^(t+1), from the first union.
- If t≥2 they also belong to H^(t-1), from the second union.
- Every odd-position witness edge (positions 1,3,5,7,9) is in R but not
  G, and is in H. In an ordered acyclic graph in which the swapping
  involution preserves layer order, each such edge must span at least two
  layer increments, while every other edge spans at least one. This
  forces at least 15 distinct layers along the 9-edge witness. With
  exactly one swapped pair per layer the model needs at least 30 vertices.

The last statement is a structural lower bound for the particular DAG
subclass, not for arbitrary countermodels.

## SAT approach and results

source/francis_swap_sat.py encodes a single graph with a fixed-point-free
involution preserving the three views, and a length-9 mismatch.
General tests consider endpoints from distinct swap pairs only.
The DAG variant has one swap pair per ordered layer; edges strictly
increase layer. The endpoint pair is the first and last layer.
The full graph alternative is intentionally budgeted. See logs;
there was no witness found in unrestricted runs through 24 vertices,
but all stopped at their conflict budgets. This is not a proof of
nondetermination or a global lower bound.

The packed matrix version exploits that the common square H and its
square K=H² are invariant under the involution, as is the union
H or (R K). Hence only one Boolean variable per pair of swapped matrix
entries is needed, and K's reachability products can be computed on
half the entry orbits. On the same ordered 32-vertex DAG SAT instance,
the baseline eager encoding had 14,726 variables and 68,922 clauses;
the packed eager version had 11,734 variables and 59,514 clauses,
both returned UNSAT (1.264s and 0.902s respectively). These are measured
single-run local solver times, not an unrestricted speedup. Adding mask
cuts did not improve these timings; they were overhead for this test.
No independent UNSAT proof trace was emitted. The exact model verifier
independently checks every walk length needed if a SAT model is found.

A lazy product encoding starts with no cubic witness variables. Every
true output lacking a true AND witness is refined by a sound blocking
clause (select one false input from each possible witness); every false
output with a true witness gains its local implication. On the same
32-vertex DAG instance this initial representation had 3,510 variables
and 23,034 clauses, but exhausted its 2,000 refinement-round cap after
adding 36,251 clauses (6.681s). A hybrid eagerly asserts all forward
implications and adds full witness constraints only for offending
positive outputs. It returned UNSAT in 27 rounds, 1.441s, slower than
the packed eager implementation. Neither was an automatic runtime
improvement; the variable-space reduction is real and scoped.

Known 154-vertex counterexample in the source is not recreated here.
The question of a general finite model bound remains open.
