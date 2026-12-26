# Complete K7 full-positive binary sole-zero local coverage for N>=6

This is a local subsystem result, not a global connection or a proof of all forced orbits. It supplements agent-double-pair-solezero.md. For K=7 we have a=2,A=4,C=5,D=6. Let X=(2,0,T) with T over {1,2} containing both symbols. When N>=6, |T|>=4. The two-pair construction of agent-double-pair-solezero.md always attaches its six nonfree orbits X,Y,W,P,Q,R, with

    R=(3,1,T'),   T' = T with its first1 replaced by0,

as a uniform contact. This does not require duplicate ones; the newly inserted leading1 preserves the full B support. Nonfree core disjointness and safety were proved symbolically without a multiplicity assumption on T other than full positive support.

If T contains at least three ones, use the previous V→U uniform exit (d=1). It applies with no further ordering restriction.

If T contains exactly two ones, define V=(3,5,T') by changing R position1 from1 to5. Its buffer is star(anchor2,depth6). Both positive symbols remain. Missing4 and6 have witnesses head3 before5, and5 before0. Since |T|>=4 there are at least two twos. Change one 2 into5 (choose first after moved0 if any, otherwise first before0); one 2 remains. This +3 edit returns exactly to uniform, while the word stays free.

If T has sole1 and it is first (so T=1·2^R, R>=3), the same V=(3,5,0,2^R) loses1 as well as missing4,6. The extra witness for missing1 is sole0 before2. Change last2→5, retaining another2 after0. This +3 edit returns uniform and stays free.

If T has sole1 and it is later (T=2^L·1·2^R, L>=1,L+R>=3), change R's first T-position 2 to5 rather than its inserted1. The result V=(3,1,5,2^(L-1),0,2^R) preserves positive support, missing4,6 have the required witnesses, and its buffer is star(anchor3,depth6). Change last remaining2→6 (+4); another2 remains since L+R>=3. This fills missing6, and the free word missing4 has uniform buffer.

Every contact from uniform R to V is a direct transfer after rotating the edited position to the head. Every exit to uniform uses common translation +3 at the chosen 2-head edit: old2 becomes5, so transfer +e6, new5 becomes1 (transfer -e2), or new6 becomes2 (transfer -e3).

## Exact all-length adaptive palette compatibility

All nonfree orbit families are already jointly disjoint from every free family. For free orbits, allow same-color self/coincidences; only overlaps with different constant prescribed reservoirs are forbidden. There are 11 regular language charts, two from the >=3-ones proof and these nine residual chart shapes (fixed markers and loops on2, with lower total number of 2 occurrences):

    V2ones     (3,5,2^L,0,2^M,1,2^R)       count2>=2, star2/6
    U2ones_M   (3,5,2^L,0,5,2^M,1,2^R)     count2>=1, uniform
    U2ones_R   (3,5,2^L,0,1,5,2^R)         count2>=1, uniform
    U2ones_L   (3,5,5,2^L,0,1)             count2>=1, uniform
    Vone_start (3,5,0,2^R)                 count2>=3, star2/6
    Uone_start (3,5,0,2^R,5)               count2>=2, uniform
    Vone_later (3,1,5,2^L,0,2^R)           count2>=2, star3/6
    Uone_lat_R (3,1,5,2^L,0,2^R,6)         count2>=1, uniform
    Uone_lat_L (3,1,5,2^L,6,0)             count2>=1, uniform.

All run lengths in these chart descriptions are allowed nonnegative, subject to stated total multiplicity lower bound. This covers the chosen adaptive exit positions, including every collapsed empty-run case.

Use exact marker-stage language products (bounded stage paths with arbitrary loops), splitting each hypothetical orbit equality into suffix and prefix, translated by q and q+1. Loops saturate any required occurrence count they fulfill; nonloop transitions count finitely. For every ordered pair with different colors and q=0..6, check nonzero cuts and zero cuts separately. agent_k7_residual_overlap.py reports zero cross-color conflicts. This is an unbounded-length exact regular-language check, not sampling of T length. Same-color short periods or orbit coincidence are harmless because constant star safety holds throughout each orbit. Thus all selected local cores and associated exits have a globally consistent prescribed palette within this family. Actual word-level replay of all 354 residual tails lengths4..12 (N=6..14) verified 226,800 states, every successor/transfer safe and each core plus free exit a single cycle.

## Orders N=4,5: genuine obstruction to the fixed architecture

These finite exceptions are not covered by the N>=6 exit table. At N=4 the only free F-orbit is represented by (0,2,4,6); a core that attaches to it with nonuniform constant star cannot separately reach a uniform free orbit. At N=5 there are 16 free F-orbits.

To test whether a different constant-star assignment could save the same six-orbit two-pair cores at these small orders, enumerate every free orbit and every possible same-tail contact from *every state* of each connected nonfree source core, not just R or the designated free portal. A contact is included if the exact transfer yields one of the 43 constant star reservoirs (42 nonuniform plus uniform). For free/free one-edit contacts, there are exactly two possible nonuniform mechanisms: fixed surplus and changed deficit, or fixed deficit and changed surplus. These exhaust the possibilities since the difference of two star vectors can be a single positive/negative unit transfer only if one surplus or one deficit cancels, or one vector is uniform.

The exact finite SMT encoding chooses one color (or absence) for each free orbit, each source core must have at least one compatible contact, and every selected nonuniform free orbit must have a compatible neighbor of strictly smaller integer rank. Rank-zero selected orbits must be uniform. This is equivalent to every selected free component reaching *some* uniform orbit, allowing multiple roots and arbitrary path lengths. A rank certificate exists whenever such paths exist (take shortest distance to a uniform root). The graph arcs include all one-edit orbit contacts with all compatible star-color pairs. Unselected extraneous free orbits are allowed, so no restrictive fixed selection is imposed.

Both N=4 and N=5 are UNSAT in this fixed-core, constant-star architecture via exact QF-LIA solver queries (0.0035s and0.103s). The independently written single-root variant is also UNSAT. Files agent_k7_small_palette_local_sat.py and agent-k7-small-palette-local-{4,5}.smt2 contain the finite exact encoding. The negative result is a limitation of this particular local construction with all six source families retained, not a proof that those orders cannot satisfy the original de Bruijn goal. A different nonconstant buffer gadget, a different core selection, or nonconstant buffers also on free orbits is needed for these small orders.

Exploratory pair-portal search additionally found no uniform-to-uniform escape using at most three additional standard pair gadgets per source, and selecting only R-star contacts cannot reach simultaneous uniform exits through depth6. These latter bounded searches do not prove impossibility; the rank encoding above is the rigorous fixed-architecture negative result.
