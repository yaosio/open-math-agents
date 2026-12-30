# Universal endpoint-shield bound

Ordinary joint structural lemma; all n≥5; no claim of unrestricted conjecture proof. Definitions from inward-charging.md. For a generic line, S counts missing matching-diagonal perimeter endpoints for which the next diagonal-inward cell is pierced (count endpoints separately on an interior-only level). Then
    S ≤ δ = 2−C+Z.
Here C counts complete levels, Z counts levels attained without any boundary endpoint. C=2 implies Z0 and no incomplete interior levels by determinant lemma, so S0. C=1 implies Z0 and S≤1 by the proof in two-defect-exclusion.md. It remains C0.

## Exact threshold proof for C0

Use shallow ascending y=sx+b, 0<s<1, r=1−s, level ℓ=y−x. Valid index range [L,R]=[max(0,−ℓ),min(N,N−ℓ)] with L+1,R−1 interior candidates. Level condition is (b−ℓ−1)/r < i < (b+s−ℓ)/r. Define increasing
f(ℓ)=ℓ+rL = sℓ for ℓ≤0, ℓ for ℓ≥0;
g(ℓ)=ℓ+rR = rN+ℓ for ℓ≤0, rN+sℓ for ℓ≥0.
For any attained level, left endpoint pierced iff f>b−1 (upper inequality automatic if some valid index pierced), right endpoint pierced iff g<b+s. Thus the left-hit set is a suffix and right-hit set a prefix of the attained-level interval. Left shields require f∈(b−1−r,b−1], right shields g∈[b+s,b+s+r), with inner candidate valid as well. All these intervals have length r<1. In C0 the prefix and suffix disjoint; their gap is the Z interior-only levels.

A double-shield level, with both endpoints missing but both inward neighbors pierced, must be interior-only. There is at most one: if two double levels both nonnegative their f values differ by ≥1; if both nonpositive their g values differ by ≥1; if one strictly negative and the other strictly positive their f values differ by >1. Thus at most Z+1 shields from gap levels.

Boundary-backed shields (levels with one endpoint pierced and other missing, inward neighbor hit) number at most TWO in total:
- For left shield on nonnegative level, f steps by1 so at most one. Backed negative left shields have right-column endpoints; at most two, consecutive rows r1<r2 with r2=r1+1 in level coordinates. Strictly positive and strictly negative backed left shields cannot coexist: corresponding top and right endpoints strictly incomparable for ascending. A level zero may join negative but not positive (f step1).
- If two strictly negative backed left shields, y(N)<N+r2 from piercing lower right row. A right-missing level is >r2 by right-hit prefix, so its inward right-end cell has row ≥N+r2 and x≤N; cannot be pierced. Thus no right shield.
- If two mixed negative+zero backed left shields, levels −1,0 and f-window width r containing −s,0 imply s<1/2. Zero left shield gives b<2−s. Any right-missing level positive; g≥rN+s but right shield requires g<b+1<3−s, hence rN<3−2s. For N≥4 and s<1/2, N(1−s)≥4−4s>3−2s, contradiction. So no right shield. Reflect 180° for right-backed count2. Hence total backed≤2.

If a double-shield gap level exists, shave one backed shield. WLOG ℓ=j≥0 by reflection. f(j)=j forces b≥j+1, and no other nonnegative left shield can coexist with it. A negative left shield requires inward bottom-neighbor cell row1, x≥2. If j≥1, b≥2 rules it out. If j=0, hitting such Q implies b+2s<2 hence b<2r, and b≥1 implies r>1/2. But right double shield at level0 gives rN<b+1<2r+1, hence r(N−2)<1, impossible for N≥4. Therefore no left-backed shields once double exists. Right-backed levels must be >j by suffix ordering, hence their left endpoints on rows ≥j+1; two such levels would include row≥j+2, y(1)>j+2, contradict hitting inward-left cell (1,j+1) of double level. So at most one right-backed shield. This proves S≤Z+2 whether or not a double level exists and finishes the universal bound.

## Global consequences

For every generic line crossing the central square, its two perimeter end components each consist of a run on one side (perhaps includes corner), and in shallow orientation vertical runs ≤2. If a long top row run begins x=a, all cells x≥a+2 in that run create inward obligations, since line crossed y=N by x=a+1 and cannot pierce inward same-diagonal cell one step southwest. Its coverer either pierces one of two already-owned perimeter witnesses (the cell itself for same slope sign, the row cell two positions earlier for opposite sign), or uses an inward endpoint shield. Reflect bottom, transpose steep. At an end that wraps around a board corner: both strictly adjacent noncorner side cells cannot be pierced for that monotone sign unless line clips that corner, in which case it misses central square. Thus the number of obligations is at least max(0,b_i−4).

In no-overlap case (Ω=0), any witness boundary endpoint uniquely identifies its owner; for fixed coverer sign and fixed owner there is at most one associated obligation (sign fixes whether witness is the monomer cell or two positions earlier). A single line cannot have two end runs meeting a corner in a centrally crossing trace. Hence charges to endpoint shields inject globally, and
    4(N−m) = Σb_i−4m ≤ total obligations ≤ Σ S_i ≤ Σδ_i.
When m=N−1, this gives e=Σδ≥4, D≥2n+4 **for all no-overlap covers**, regardless of defect budget. More generally with overlaps one can conservatively charge up to 4Ω extra obligations (at most two mappings per owner at a duplicate endpoint, and r owners contribute at most 2r≤4(r−1) for r≥2), but this bound is presently too weak for arbitrary overlaps. Do not claim unrestricted D≥2n+4 from this note alone.

The universal shield theorem is a reusable combinatorial-geometric invariant. To progress globally, seek stronger overlap charge, induction across nested rings or exact global owner-set constraints; excluding isolated constant defect thresholds cannot itself finish an unbounded problem.

## Universal overlap-corrected charge theorem (stronger)

The conservative 4Ω bound above can be sharpened to 2Ω by GROUPING rather than charging separate coverer choices. Consider all boundary-run inward obligations, choose any covering line for each obligation's Q, and group by (perimeter witness B, matching slope sign σ of chosen coverer). The covered inward cell Q is then uniquely determined by B and σ, including at corners (a singleton extreme level has no such inward cell). Thus select a common coverer j for every obligation in that group without changing witnesses or signs.

If B has r_B owners, at most one obligation per owner belongs to this group. For a fixed owner sign, P=B if sign same, otherwise P lies two perimeter cells farther in its boundary run than B on the same side. At a noncorner B that side and orientation within the run are determined. At a corner B, two possible side extensions would require that same owner pierce B and the two cells at distance2 along both incident sides. These three centers form a forbidden triple, determinant 4=max L1 edge distance 4, so impossible. Thus ≤r_B obligations in a group. If common coverer j hits B, it is one of the r_B owners, but cannot itself be an obligation owner in that group since it pierces Q while all obligation owners miss Q. Hence group has ≤r_B−1 obligations. Otherwise j uses one shield (j,B), and remaining obligations ≤r_B−1. Distinct groups have distinct charged shields since sign σ of coverer is fixed; at most two groups per B. Summing proves
    total obligations ≤ Σ S_i + 2Σ_B(r_B−1) = Σ S_i + 2Ω.
Combine with lower bound R≥Σb_i−4m=4(N−m)+Ω and universal S_i≤δ_i:
    4(N−m)+Ω ≤ Σδ_i+2Ω,
    e=Σδ_i+Ω=D+2m−4N ≥ 4(N−m),
    **D+6m ≥ 8(n−1)**.
This holds for any generic cover with every line meeting the central square, and n≥5. In particular, for a generic smallest hypothetical counterexample, m=n−2, so D≥2n+4 **without any assumption on overlap**. The inequality also gives reusable restricted-family bounds, e.g. if every centrally crossing line has d≤3, then m≥ceil(8(n−1)/9). It does not prove the original n−1 global lower bound, because arbitrary shallow/steep lines may attain many diagonal levels. We should now seek structural controls beyond merely increasing constant D thresholds.
