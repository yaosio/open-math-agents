# Five disjoint 3-flats cannot be retained in a 50-point difference basis in F₂¹⁰

**Theorem (exact finite structural obstruction).** Suppose A⊂F₂¹⁰, |A|=50, A+A=F₂¹⁰. There are no five pairwise disjoint affine 3-flats B_i⊂A whose directions V_i are all contained in a common 6-dimensional subspace D and satisfy V_i∩V_j={0} for i≠j.

This is stronger than merely ruling out Wu's actual unchanged 40-point core. It rules out the entire five-linear-fibre family, and the ten remaining points are unrestricted. It is not a global lower bound for covering codes; four or fewer such flats remain possible.

## 1. Quotient geometry forced, not assumed

Each B_i has size8, and their disjoint union B has size40. Since V_i⊕V_j=D, two such flats in the same D coset would intersect, so the five quotient labels distinct. Their pair sums must be distinct too: if two coincide, there are four distinct labels forming a parallelogram. All three opposite pairings then give collisions, so at most seven distinct nonzero quotient pair sums remain. The core covers at most 7·64+35 nonzero sums (35=5·7 internal directions). Ten extra points contribute at most 10·40+C(10,2)=445 new sums, yielding at most928<1023, contradiction.

In F₂⁴, a five-label Sidon set is a translate of {0,e₁,e₂,e₃,e₄} for a basis: translating a label to zero leaves four linearly independent labels, since dependencies of size≤4 would repeat a label or pair sum. Appending their sum gives a six-label perfect pair-sum set, in which all fifteen unordered pairs produce the fifteen nonzero quotient elements exactly once.

Translate by a point with this sixth quotient label, so sixth label is 0 and the five core labels are v_i. Denote the sixth D coset E. The five B_i cross products cover exactly 640 vectors in ten nonzero quotient cosets. The 35 internal core directions are distinct. Thus the 348 holes split into H=D∖⋃V_i of size28, and five full cosets v_i of size64 each.

## 2. Exact mixed-fibre bound (arbitrary spread, no field-line hypothesis)

An added point in E covers 40 holes against B. One outside the six labels has unique quotient v_i+v_j, and its cross sums with B_i,B_j hit exactly 16 holes in cosets v_j,v_i, and no others. One in the same quotient as B_i but outside B_i covers exactly four D holes: its B_i cross sum is a nonzero translate of V_i, each other V_j meets that translate in one distinct point, so four of its eight values are already covered and four missing.

The arguments in agent_wu_mixed_core.md therefore apply without change:
- Let h,r,s count extra points in E, outside six labels, and in five B_i fibres respectively. Raw counts 24r+36s≤97 and C(h,2)+C(r+s,2)+4s≥28, plus the two remaining h=7 contradictions, imply h≥8.
- All h E points must meet all eight parallel classes of every V_i. If a class is missing, 8 holes in quotient v_i remain; outsiders of type r contribute at most one per point to that class (transverse directions), and repair by type s would consume too many internal E pairs to cover the 28 D holes. See the complete cases in that note.
- A projection-complete E subset of size h=8 can have at most nine D holes repaired by its two outsiders (4+4 plus one pair). For h=9 its lone outsider can repair at most four D holes. For h=10 it must itself cover all 28 directions in H.

## 3. Six exact direction templates

Identify D with F₂³⊕F₂³. By linear isomorphism, normalize two of the five complementary directions to horizontal and vertical, a third to the graph of the identity. The others are graphs of invertible 3×3 matrices M,N such that I+M,I+N,M+N are all invertible. A matrix M with M and I+M invertible has characteristic polynomial with no linear factor over F₂, hence irreducible of degree3. There are exactly two monic irreducible cubics, reciprocal to each other, and their companion matrices give the two conjugacy classes. Interchanging the coordinate factors sends slopes to inverses, so we may fix M=(2,4,3) in column-mask notation. Common conjugation preserves the first three directions.

The exact tiny group enumeration in agent_five_spread_classes.py checks all 2⁹ binary matrices, obtaining 168 invertible matrices, 48 with I+M invertible, and the two 24-element conjugacy classes represented by M and M⁻¹. For fixed M there are 12 admissible N; conjugation by the seven-element centralizer of M has six orbits:
N=(3,6,7), (3,7,5), (4,3,6), (5,1,2), (6,7,5), (7,5,1),
of sizes 1,7,1,1,1,1. The five singleton classes correspond to commuting slopes (field-line cases); the orbit of size7 is noncommuting. It is sufficient to check these six templates. No claim is made that the six classes are inequivalent under all permutations of slopes.

## 4. Exact normalized projection catalogue

For each template and each h=8,9,10, enumerate subsets of the 64-point sixth fibre meeting all eight cosets of the five directions. Translate within D to normalize one member to zero. For the first direction:
- h=8: all classes singletons; row0 contains 0.
- h=9: exactly one doubled class; translate it to row0 with one member 0.
- h=10: either one triple class, or two double classes; translate one nonsingleton class to row0 with member0.

Choose the remaining row0 members and any other doubled row. Process rows in order, choosing one point per singleton or two per double class. Track an 8-bit hit mask per other direction. Discard a branch when remaining points cannot fill all missed classes. This exhausts normalized subsets; translation preserves their difference sets, and outsiders are not needed to decide whether a deficit is repairable by raw counts. At leaves form all within-E pair sums exactly and count missing directions from H.

The independent C++ checker agent_five_spread_catalogue.cpp, with direction files from the Python classifier, takes about 0.46s total on the test CPU. Counts in agent-five-spread-catalogue.log; condensed:
| Template classes | h=8 leaves by D-hole count | h=9 | h=10 |
| --- | ---: | ---: | ---: |
| commuting (each of five) | 21:4 | 18:56 | 7:84, 14:1008, 15:1596, 18:392 |
| noncommuting | none | none | 12:24 |

The displayed leaf counts include possible repetitions under translation; this has no effect on impossibility. All commuting h=8 candidates miss21 (>9 repair allowance); h=9 miss18 (>4); h=10 minimum7 (>0). Noncommuting case has no h=8/9 candidates, and pure10 misses12. Hence every template is impossible.

Replay:
```sh
python radius2/agent_five_spread_classes.py
g++ -O3 -std=c++17 radius2/agent_five_spread_catalogue.cpp -o /tmp/five_spread
/tmp/five_spread < radius2/agent-five-spread-classes.txt
```

The general obstruction contains Wu's actual fixed 40-point core, which is independently audited by agent_wu_mixed_core.py. Wu's published code contains 51 total points with zero; the theorem shows that beating it by one cannot retain those five complete complementary flats, irrespective of where ten arbitrary extra points are placed.
