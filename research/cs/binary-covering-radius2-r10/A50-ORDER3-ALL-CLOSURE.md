# Excluding all affine symmetries of order three
Exact finite arithmetic, independently replayed. This excludes a structural family, not all 50-point difference bases. The previously proved fixed-dimension-four/zero/eight cases and the global Walsh bound |Ahat|<=16 are prerequisites (A50-ORDER3-FIXED4-CLOSURE.md, A50-PROJECTED-PARITY-SEARCH.md).

## Moving dimension four, fixed dimension six
Write F=F2^6, W=F4^2. Whole nonfixed triples are scalar orbits, on five projective lines. With a fixed points, b triples, each line has at most b-9 triples by the Walsh cap, and fixed and moving difference coverage forces the six ordered population shapes (a,m_1,...,m_5):
(14,2,2,2,3,3); (11,1,2,2,4,4); (11,1,2,3,3,4); (11,1,3,3,3,3); (11,2,2,2,3,4); (11,2,2,3,3,3).
Project F onto F2^k, leaving W unchanged. Let n_i(q) be the number of blocks of type i at projected fixed label q (i=0 for individual fixed points). Set C_ij(h)=sum_q n_i(q)n_j(q+h); D_i(h)=(C_ii(h)-[h=0]sum_q n_i(q))/2. Put L=2^(6-k). Every valid projection must satisfy, for all h:
* sum_i D_i(h)>=L-[h=0];
* for i>0, C_0i(h)+D_i(h)+[h=0 and m_i>0]+sum_{j<l; j,l>0; j,l!=i} C_jl(h)>=L.
These are necessary capacities for each fixed/projective difference. Distinct projective types give precisely one difference orbit on each of the other three types. Repeated type gives one nonzero orbit plus one fixed difference. Intra-block sums only supply own type at h=0.
For each nonzero projected fixed character, g_i is its sum over n_i and s=sum_{i>0}g_i. The joint Walsh inequalities are |g_0+3s|<=16 and |g_0-s+4g_i|<=16 for all i>0 (a nonzero W character annihilates one projective type). Normalize coordinate signs independently by translating F so the first nonzero g_i of that coordinate is positive.

Exact 1D split enumeration yields 124,3,26,92,93,148 profiles. Reconstruct 2D from both 1D margins: 12031,0,84,1488,858,1299 profiles. Reconstruct 3D by all three compatible 2D margins; for each type, the unknown half-table is uniquely propagated from its first cell along the cube edges. Remaining counts are 35448,0,0,1008,0,0. The ordered-join implementation and unrestricted recomputation give byte-identical 3D outputs. Reduce 35448 and 1008 to 287 and 6 by invertible linear changes and sign normalization. The independent Python verifier enumerates every GL(3,2) map and confirms these representatives cover the exact 3D catalogue. For each representative, join all three additional 3D margins for a 4D lift, matching their pairwise intersections. There are 616 and 6 compatible joins, 900 and 6 integer full-table reconstructions, and zero passing all 4D inequalities in both independent C++ and Python implementations. No 4D projection means no actual six-dimensional configuration.

Reproduce (in this directory):
    g++ -O3 a50_order3_f6_projection.cpp -o /tmp/f6
    /tmp/f6 1 > a50-order3-f6-proj1.txt
    /tmp/f6 2 < a50-order3-f6-proj1.txt > a50-order3-f6-proj2.txt
    /tmp/f6 3 < a50-order3-f6-proj2.txt > a50-order3-f6-proj3-audit.txt
    g++ -O3 a50_order3_f6_proj_ordered.cpp -o /tmp/f6ord
    /tmp/f6ord 3 < a50-order3-f6-proj2.txt > a50-order3-f6-proj3.txt
    cmp a50-order3-f6-proj3{,-audit}.txt
    g++ -O3 a50_order3_f6_proj_reps.cpp -o /tmp/f6reps
    /tmp/f6reps 4 a50-order3-f6-proj3-reps.txt < a50-order3-f6-proj3.txt
    python verify_a50_order3_f6_k4.py

The representative file is supplied; the Python audit checks its entire coverage, not merely the supplied representatives.

## Moving dimension eight, fixed dimension two
a=2, b=16. Normalize the fixed pair to {0,1}. Both fixed directions 2,3 must be covered by repeated projective types. Any projective hyperplane of PG(3,4) has population <=7 by Walsh cap. Each projective line lies in five hyperplanes, so 16+4*line_population<=35; every line has population <=4. A point of multiplicity4 cannot coexist with any other occupied point, contradiction.
Pick a repeated point, project W along its F4-line onto F4^3. If its multiplicity r=3, every other projected point has population <=1, with 13 remaining blocks. If a triple exists, choose it. Otherwise choose a double whose fixed difference is 2 or 3; by affine relabeling preserving the fixed pair, the double labels are {0,2}. There must be at least one other repeated point to cover the other missing fixed direction. Thus some nonzero projected type has population2. For r=2, remaining mass14, every projected type has population<=2. For either r, every projected projective line has population<=7-r by lifting it to a hyperplane through the kernel. Pair capacity at each nonzero projected W orbit (at least 16 preimage orbits) is bounded by
    (2+3r)*m_l + m_l^2 + sum_{p<q; p,q,l distinct collinear} m_p*m_q.
Here m_l^2 correctly overestimates all repeated and intra-block contributions even when blocks with identical projected labels occur. Exact profiles normalize two highest-populated nonzero points. r=3: none. r=2: 48 labeled profiles, exactly the already audited a8 fixed-dimension-four profile set, a single projective semilinear orbit. Independent enumeration using the less restrictive m_l^2 formula confirms exactly this set; the prior profile orbit calculation confirms all 48 have one supplied representative.

For r=2, projected W=0 root point multiset has fixed-label masses (4,1,3,0), since the two collapsed triples had labels {0,2}. Each nonzero projected type carries a multiset of one or two fixed labels, allowing repeated labels. At each of 21 nonzero W representatives and each of four fixed differences there must be at least four unordered pair contributions, since the original W kernel has size four. Exact CSP counts fixed label convolutions and stops branches only when remaining capacity cannot fill the deficits. Zero completions in 102989 nodes. Independent implementation explicitly constructs each candidate's projected actual point multiset, counts unordered pair differences at one representative of each W orbit, and reverses tie and candidate orders: 107830 nodes, no complete cover. Therefore no f=2 case.

    g++ -O3 a50_order3_f2_repeat_projection.cpp -o /tmp/f2p
    /tmp/f2p 2 > a50-order3-f2-repeat2-profiles.txt
    /tmp/f2p 3 > a50-order3-f2-repeat3-profiles.txt
    g++ -O3 verify_a50_order3_f2_repeat_profiles.cpp -o /tmp/f2audit
    cut -d' ' -f2- a50-order3-f2-repeat2-profiles.txt | tr -d ' ' | /tmp/f2audit 8
    /tmp/f2audit 11 </dev/null
    python a50_order3_a8_profile_orbits.py
    g++ -O3 a50_order3_f2_repeat_label.cpp -o /tmp/f2l
    /tmp/f2l < a50-order3-f2-repeat-rep.txt
    g++ -O3 verify_a50_order3_f2_repeat_label.cpp -o /tmp/f2la
    /tmp/f2la < a50-order3-f2-repeat-rep.txt

The projected double-profile set equals the earlier a8 file when spaces and PROFILE tags are removed. Together with previous cases all affine order-three actions are impossible.
