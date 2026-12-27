# Constructive search for a 49-column code (A50 difference basis)
As of 06:20 UTC Dec 27, no positive witness. The separate LOWER-BOUND-49.md proves the ordinary lower bound; this document describes constructive search only.

A candidate 50-point basis A in F2^10 must meet each hyperplane side in at least16 points. The capacity product requires side size at least15; for a 15/35 partition, cross excess is 525-512=13. In the group algebra of the hyperplane F2^9 over F2, writing T,B for the side indicators, T*B=J+S where |supp S|<=13 and J is the all-ones function. Since T*T=delta_0 (odd size) and T*J=J, this gives B=J+T*S. But |supp(J+B)|=477 >15*13. Contradiction. Thus Walsh cap18 is necessary.

Project onto F2^9. For d!=0, at least two unordered pairs must have projected difference d; for d=0 at least one pair is necessary. Each point receives a tag b_i in F2. For d!=0 with exactly two projected pairs ij and kl, their tag parities must be opposite, giving b_i+b_j+b_k+b_l=1. If d=0 exactly one projected pair ij, its tags must differ. Therefore every exact-size bucket supplies one linear equation over F2. Global affine shear lets one fix the tag of a basepoint and nine independent projected differences. The surviving affine solution space is enumerated exactly (with explicit free-bit cap, never reached in the tests below), and each lifted multiset checked for all pair buckets and Walsh cap.

**Move-level parity obstruction.** Suppose XOR of selected tight-bucket equations gives 0=1. Let D be the selected difference directions and E the union of indices of their endpoint pairs. If moving point i from a to p, with i outside E, then all old pairs in these tight buckets remain. If p is outside the set {x_j XOR d : j!=i, d in D}, no new pair enters any selected bucket. All contradictory equations survive. Thus such a move cannot produce a liftable projection. Intersect the necessary move masks from many independently generated contradictions. The implementation includes j=i in the set (harmless weakening). Each elimination order can give different contradictions; multiple passes improve pruning. This is an exact necessary condition, not an approximate scoring heuristic.

Reproduction (source files in this directory; Wu construction in wu50.json):
```sh
python -c 'import json; print(0,*json.load(open("wu50.json")))' > a50-wu-points.in
g++ -O3 -march=native a50_wu_all_q9.cpp -o /tmp/a50wuq9
g++ -O3 -march=native a50_generic_parity_lift.cpp -o /tmp/a50generics
g++ -O3 -march=native a50_generic_projected_moves.cpp -o /tmp/a50genmoves
g++ -O3 -march=native a50_parity_guided_multipass.cpp -o /tmp/a50guidedmulti
/tmp/a50wuq9 < a50-wu-points.in > q9.log
awk '$4<=2{print $NF}' q9.log |tr ',' ' ' > q9near.in
/tmp/a50genmoves 9 2 < q9near.in > q9moves1.in
/tmp/a50genmoves 9 0 < q9moves1.in > q9moves2.in
/tmp/a50generics 9 < q9moves2.in > q9moves2lift.log
/tmp/a50guidedmulti 2232 4 < q9moves1.in > q9guided2.in
/tmp/a50generics 9 < q9guided2.in > q9guided2lift.log
```
The exact q9 projection screen examines all 1023 one-dimensional kernels and 52,173 deletion pairs. 60 have zero projected deficit, 84 deficit1, 24 deficit2. Of the 60, 57 inconsistent, remaining 3 no lift. From 120 distinct qualifying sorted profiles, 3,060,890 one-point moves give 2,232 distinct projected covers, all parity inconsistent. Next depth: 54,882,933 moves give 136,548 distinct projected covers. Exactly 24 satisfy parity, no valid lift, best deficit14. Ordinary coverage enumeration 12.860s plus parity lifting/filter 3.936s. One-pass contradiction-guided variant 3.038s, four-pass incremental variant 1.226s plus final exact lift 0.029s. All 24 labelled profiles matched independently, not just the counts. One four-pass run tested only 2,885,497 of 54,882,933 possible moves; of those, 20,578 passed projection capacity and 24 unique survived parity and Walsh. Timings measured on same cloud CPU, same input, shell wall clock; not compared against a paper's hardware. This is around 13x faster for this scoped search, not an unrestricted existence/impossibility proof.

Separate experiments: 174,251 two-dimensional kernels, 8,886,801 deletion profiles, retained 2,000 zero-deficit quotient profiles. All necessary Walsh conditions pass, 15,648 exact tag assignments evaluated, no q9 lifts. The four-bit core6 restricted projected-move family had 13 canonical classes at depth1, then 137 at depth2; all exact mask-check negative. The q7 targeted move heuristic gave 71/100 valid projected candidates in 5,000 steps each versus 1/100 in 10,000 random steps each; no actual q8 lift found. These are scoped searches, not evidence of global impossibility.
