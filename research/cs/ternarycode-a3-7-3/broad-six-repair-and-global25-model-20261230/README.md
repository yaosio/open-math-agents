# Broad exact augmentation radius six; normalized near-code radius ten

All 96,271 new valid99 corpus families, previously screened through
five removals, now also have exact six-removal exclusion. First1000
pilot completed in8.35683s, remaining95,271 completed in655.525s
(432,622,012 recursion nodes, 111,744,166 candidate instances peeled).
Together with the earlier 3735 six-exchange-closed classes, any possible
100-code intersects every one of these 100006 known classes and
their isometric copies in at most 92 words. The BFS corpus is still
not closed: no claim that these are all size99 families.
Use the prior audited global_valid99_augment_circuit_peel.cpp source,
same checkpoint and prior smaller-radius checks. Reproduction command:
./circuit corpus.chk 6 3735 4735 90
./circuit corpus.chk 6 4735 100006 900
No time caps reached, no actual size100.

The six new normalized near100 phases have one D2 collision each.
Removing either collision endpoint gives twelve valid99 parents
(included exact literal words). Independent small ambient augmentation
screen r<=2,3,4, then the audited circuit method r=5,6,7,8,9,10
gave zero extension in every case, all completed. Thus a hypothetical
100-code overlaps each in at most 88 words. r10 all12 took14.34s.
Full exact thin SAT with the six new optional phases and older
constraints capped all6, UNKNOWN; no proof or candidate.

New model adds both verified global 25-word forbidden cores from
full-anticode-deficit-branching-20261230, under all translations and
cyclic coordinate rotations, plus exact at-least-11-missing unary
counter on each of the 12 parents. Script takes existing thin
guided26 bundle and exact lift word map. All cuts are logically
necessary for actual100, not guessed symmetry. Solver pilot ongoing
with two optional phase hints and 420 seconds each; not a result.

Attempted to combine two 25-word masks (same underlying 26 core)
to forbid their 24-word intersection: both differing words proved
absent under intersection, 11 new sequential absences found.
Residual full clique LP remained 102.1783 and no certificate, so
do NOT claim a 24-word forbidden core. Deficit-budget re-cover
with exact singleton/clique repair costs tried all <=3 removals
on each of six tetra duals, no smaller core. These attempts are
documented as negative scoped research results only.
