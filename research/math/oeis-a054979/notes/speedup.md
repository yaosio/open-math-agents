# Active-set re-solving

Given an LP dual certificate, retain every inequality with a nonzero
dual multiplier, together with all per-prime at-most-one-state rows.
The existing dual is still feasible for the relaxed LP, so it certifies
the same objective upper bound despite omitted inactive rows. Re-solve
on this much shorter set and add only currently violated valid constraints.
This does not need a trusted solver: each newly chosen inequality and final
dual is independently checked in rational arithmetic.

Matching test, cutoff 60,000, round 10 (same state weights and exact
bound 2054):

- Full adaptive LP: 352,690 rows, 16.21 seconds.
- Warm support-only LP: 6,131 rows, 0.34 seconds.
- 98.26% fewer rows, approximately 47.7x lower observed solve time.
- Both yield the same exact rounded exponent bound. The objective values
  differ by about 1.0e-8 because the support-only LP starts from a rounded
  dual and inactive constraints are not retained. This is a same-instance,
  same-certified-bound timing, not a claim of bit-identical LP optimizer output.

Then adding small violated aggregates/forbidden tuples further improved the
certificate, without reinstating all old rows. Changing cutoff to 80,000
and 120,000 uses the same sound certificate-state description (every final
row is checked at the new cutoff). See active*.log and the compressed
certificates. These are finite upper bounds on the normalized ratio,
yielding necessary conditions for a hypothetical counterexample, not a proof
of its nonexistence.
