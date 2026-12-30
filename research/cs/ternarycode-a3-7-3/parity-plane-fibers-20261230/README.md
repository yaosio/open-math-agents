# Global geometric heavy-fiber rules in a three-coordinate parity plane
2026-12-30 UTC. No size100 solution yet. All statements are necessary
for arbitrary size100 ternary length7 distance3 code.

Project to any 3 coordinates. In F3^3 consider any parity plane
P={a x+b y+c z=d}, a,b,c nonzero (normalize a=1), |P|=9,
outside size18. Every plane prefix has6 outside neighbors at Hamming
distance1; each outside prefix adjacent to exactly3 plane vertices;
all18 neighbor triples distinct, and each triangle's plane vertices
mutually distance2. Call a fiber heavy when occupancy>=7. Such a 4D
fiber extends to a perfect9, so each adjacent fiber cap9−t.
Write H heavy set, e_p=t_p−7 on heavy, 0 otherwise. If an outside
prefix has a heavy neighbor, occupancy<=2−max adjacent e. Let U be
number of outside prefixes with no heavy neighbor. Since max>=sum/3
and each heavy contributes to6 outside prefixes, sum over covered
outside <=2(18−U)−2 sum e. Plane sum <=54+|H|+sum e.
Thus total <=90+|H|−2U−sum e+Σ_uncovered t_x.

If h>=7 then U=0 (at most2 low vertices); total<=99.
If h=6, U<=1 because neighbor triples distinct. U0 -><=96.
U1: if t_x>=7 at uncovered x, its three low neighbors each<=9−t_x
rather than6, reducing bound by3(t_x−3), total<=103−2t_x<=89.
If t_x<=6 total<=100−sum e; to reach100 requires all heavy7,
all three low6, x6, all other outside2. For any size6 4D tail code,
independent enumeration anchored at0000 classifies possible size6
adjacent sibling codes: 832 of928 have zero,96 have exactly2. Here
x must admit three neighboring size6 fibers, whose prefixes are
pairwise distance2; their tail sets must be disjoint. Three from two
available distinct sets impossible. Therefore h<=5.

If h=5, exact combinatorial geometry 126 possible 5-heavy subsets:
45 have U0,54 U1,27 U2. U0 gives total<=95, U1 with t_x<=6 gives
<=99, with t_x>=7 gives <=102−2t_x<=88. Thus only the27 U2 shapes
possible. Each 6-subset contains one forbidden5 subset, checked
all84. For U2, if one uncovered t>=7, the three adjacent low
penalty3(t−3), other<=9 gives <=109−2t<=95; hence both<=6.
Total<=91+sum t_x−sum e, so sum uncovered counts>=9+sum e,
implies each>=3 and heavy excess sum e<=3. This proves all added
plane shape and deficit implication clauses.

35 projections ×12 normalized parity planes: first family 35,280
six-literal cuts, strengthened family 41,580 five-literal forbidden
heavy shapes; conditional allowed-shape bounds and shared plane
excess thresholds add stronger constraints. Exact geometry replay and
all928 local six-fiber adjacent-code counts independently verified.
No requirement that a 100-code actually has any heavy fiber; these are
necessary conditional constraints. Four known99 seeds have zero heavy
fibers in all420 planes. Avoid conflating restricted heavy-plane
construction with exhaustive global search.

Low latest capped B3 model added1022 independently validated pure-word
clauses; append delta to94722 ->95744, forward verification DERIVATION.
Active next low model incorporates full actual covariance, global F7
gap, all strong local and plane shape/deficit clauses, current global
E3<=1136 and restored intact core<=57. High older covariance1138 run
still productively solving; update after cap. 
