# Fixed Wu 40-point core: impossible 50-point extension, including mixed fibres

This is a **restricted obstruction**, not a general lower bound for the problem. The target is a size-50 set A in F₂¹⁰ (including zero after translation) satisfying A+A=F₂¹⁰. The source is Stephen Wu's 50-column code (51 points with zero), [arXiv:2608.27494](https://arxiv.org/abs/2608.27494), Table 1. Wu's construction arose by annealing a 51-column ADS-like seed; the paper also reports a seven-hole plateau at 49 columns.

## Extracted geometry
The 40-point core B in Wu's set is exactly the vertices having 13 repeated-sum incident edges. Its 780 unordered pairs have 640 sums once and 35 sums four times. It comprises five disjoint affine 3-flats:
- {0,32,341,373,576,608,789,821}
- {1,65,183,247,256,320,438,502}
- {2,86,128,212,771,855,897,981}
- {4,16,391,403,742,754,869,881}
- {15,173,366,460,559,653,846,1004}

All directions V_i are subspaces of a common 6-dimensional D, pairwise intersecting only in zero. The 348 holes of B+B split into 28 nonzero directions in D not in any V_i and five entire D cosets (320 vectors). There is an affine D coset E=8+D containing all 64 vertices having 40 new sums against B. Every other potential point has 16 such sums (640 vertices) or 4 (280). Shift the quotient origin by 8; then E has label zero and B_i has quotient label v_i. The six labels {0,v_1,...,v_5} form a perfect pair-sum set in F₂⁴: their 15 distinct pair sums are all nonzero labels. In particular any label not among these six is uniquely v_i+v_j (i≠j).

These properties, listed core and original Wu set, are audited in agent_wu_mixed_core.py by exact XOR operations. D missing directions are denoted H. The 16-hit outside points, in a quotient v_i+v_j, have B-cross sums in missing cosets v_i and v_j, with eight per coset. The 4-hit outside points are in the same quotient as some B_i and their new B-cross sums all lie in D, in one parallel translate of V_i. All other B-cross sums are already covered.

## Mixed extension elimination
Let the ten additional points have h in E, r outside the six distinguished quotient labels, s in the other five distinguished fibres. Then h+r+s=10. The raw sum count forces
40h+16r+4s+C(10,2)≥348, hence 24r+36s≤97.
Since all 28 D holes must be covered,
C(h,2)+C(r+s,2)+4s≥28.
Together these immediately exclude (h,r,s)=(7,3,0),(6,4,0), and leave only the nonnegative patterns (10,0,0),(9,1,0),(9,0,1),(8,2,0),(8,1,1),(8,0,2),(7,1,2),(7,2,1).
For (7,1,2), the 320 cross-coset holes get at most 40h+16r=296 B-cross sums. Pairs E–r cannot help: they land in an already covered v_i+v_j quotient. Pairs E–s contribute at most 14, other extra–extra pairs at most 3. Total≤313, contradiction.
For (7,2,1), D bound is exactly 28, but at least the two r–s pairs are not in D, contradiction. Thus h≥8.

### E projection completeness is compulsory
For each i, the h E points must meet all eight parallel classes of V_i in E. Otherwise an absent class corresponds to 8 uncovered points in missing quotient v_i. Every r–B contribution in this quotient is a translate of a transverse V_j, so intersects the uncovered class in at most one point. E–r never helps. Extra–extra not involving E contributes at most one point (since h≥8). The only other source is E–s for s in quotient v_i.

If no s in v_i, at most r+1≤3 points can be filled. If exactly one s in v_i, at least 6 E points must be in a single V_i class (at least 8 when h=9 and s=1). For h=8 this consumes at least 15 internal pairs whose sums lie in V_i, leaving at most C(8,2)−15+4+1=18 D holes fillable in the case r=s=1. If h=8 and s=2 in different distinguished fibres, s–s lands in a covered quotient, and filling the absent class forces all eight E points into one class, also impossible. For h=9 the ≥8 E points in one class consume ≥28 internal pairs, leaving at most C(9,2)−28+4=12 D hits.

The final case has h=8, r=0, s=2 in the same distinguished fibre i. If the two s have different V_i offsets, the absent class can only be hit by E points in two different source classes; all eight must be in these two, consuming at least 2*C(4,2)=12 internal pairs, so D coverage≤28−12+8+1=25. If the two s have the same V_i offset, at least four E points lie in one source class, consuming six internal pairs. Their s+B_i D-hole sets coincide (≤4 total) and s+s in V_i already covered. D coverage≤28−6+4=26. All contradictions. Hence the simultaneous projection condition is necessary even with outsiders.

## Exact projection catalogue
For h=8, each V_i projection is bijective. Translate the E set in D so one member is zero, and take one point per class of V_0. For h=9 each projection has exactly one doubled class and seven singletons. Translate one member in the doubled V_0 class to zero; then row 0 contains 0 and one other chosen member, and each other row exactly one point. Translation preserves projection completeness and all within-E differences, so no assumptions on behaviour of outside points are needed to reject nonexistent E subsets.

A DFS enumerates these row choices, tracks an 8-bit coverage mask and used duplicate budget for each of the four other V_i projections. Reject an extension if it exceeds the allowed duplicate budget or remaining points cannot meet every class. This is exhaustive by construction: any valid E subset normalized as above follows some branch, and every discarded branch violates a necessary condition.

On the actual Wu directions: h=8 exhausts **26 nodes**, no leaves; h=9 exhausts **2,621 nodes**, no leaves. Combined Python runtime approximately 0.03–0.06 s. Thus every mixed extension of B by ten points is impossible. For h=10, projection completeness again follows because E–E pairs lie in D. Each projection either has one triple class or two double classes. Normalize the first such class to row 0, containing zero. The DFS tracks at most two duplicate arrivals in each of the four other projections, and exhausts 448,184 nodes in 13.916 seconds. Exactly 24 normalized complete leaves remain (possibly repeated under translation), every one missing exactly 12 of the 28 D directions. Therefore the pure h=10 case is also excluded on the actual Wu geometry, without assuming equivalence to a standard F₈ spread.

This eliminates a whole large family of 49-column improvements that leave Wu's five affine 3-flats intact, but does not rule out solutions changing that core.
