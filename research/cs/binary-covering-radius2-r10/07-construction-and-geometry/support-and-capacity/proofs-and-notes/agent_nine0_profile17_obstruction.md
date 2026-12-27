# Excluding the 17 + seven 4 + one 5 quotient-nine profile

**Theorem (exact ordinary proof, finite certificate plus geometry).** A 50-point difference basis of F₂¹⁰ cannot have, in a quotient by a six-dimensional kernel D, support consisting of an affine 3-space H of eight labels plus one exterior label, with seven H-fibres of size4, one H-fibre of size5, and the exterior fibre of size17.

This uses the independently established no-affine-4-flat obstruction for a 50-point difference basis (no-affine-4flat.md). It is not an impossibility claim for all quotient9 profiles. The 18-exterior / eight four-fibre profile is excluded separately in agent_quotient9_obstruction.md.

## 1. Setup and near-tiling lemma

Translate H so the size5 fibre S has label0; denote the seven size4 fibres A_x, x≠0, and exterior fibre B, size17. Identify fibres with subsets of D using linear quotient representatives. The sets B+A_x and B+S must cover D. For every d∈H∖{0}, four pair-sum multisets indexed by unordered {x,x+d} (including S) cover D with total capacity 3·16+20=68, four surplus.

**Lemma.** If a four-set X and a 17-set B in D cover D by X+B, deleting some b∈B yields a 16-set exactly tiling with X.

Proof. Write convolution 1_X*1_B=J+E, where J is constant-one and E nonnegative integer mass4. Modulo two, 1_B*1_B=δ₀ (odd B, every off-diagonal pair counted twice) and 1_B*J=J. Thus 1_B*(E mod2)=1_X+J over F₂, support size60. The support of E mod2 is even of size at most4; size≤2 would give B-sumset size≤34. So E is an indicator of four distinct points. At nontrivial c, Ehat=Xhat Bhat, and |Ehat|≤4. Since Xhat even and Bhat odd, any nonzero Xhat forces |Bhat|=1; therefore |Ehat|=|Xhat| at every character. Their difference multiplicities agree.

Four-sets with identical difference multiplicities are translates in a binary vector space: if X is planar its directions are determined. Otherwise its six distinct nonzero differences identify its affine direction 3-space S_X and unique missing nonzero element t, XOR of its four points. Such a tetrahedron is a transversal of the four t-cosets in an affine S_X-coset. Of the sixteen possible choices of one point per coset, eight have XOR t; translation by S_X acts freely and transitively on these (no nonzero period of a tetrahedron). Thus E=X+z.

If X planar, B occupies all sixteen parallel cosets with exactly one double; delete one point there. If tetrahedral, translate X into S_X. Were z∉B, each a∈X would have two distinct other a'∈X with z+a+a'∈B, forming a four-cycle on X. Its four differences are distinct. Hence B contains ≥4 points in z+S_X, whereas convolution in that coset has mass8+4=12, requiring exactly three B points. Contradiction. Thus z∈B and delete z. ∎

## 2. Common 16-point tile and rank

A four-set is planar iff its XOR t is zero; otherwise call it tetrahedral. If X tiles exactly with B₀ of size16, its nonzero XOR t is a period of B₀: for c(t)=1, Xhat=±2, forcing B₀hat=0; Fourier inversion gives periodicity.

For every tetrahedral A_x use the lemma to delete b_x from B. It is the unique unmatched B point under t_x. Equal XORs give equal unmatched points. For independent t_x,t_y, inspect cosets of their 2-space. Each coordinate direction has just one mismatch edge on B. A two-point partial 4-coset contributes two mismatch edges in some direction, impossible; singleton or triple contributes one in each. Thus exactly one partial 4-coset, and |B|≡1 mod4 forces singleton, the common unmatched point. Hence all tetrahedra tile with a common B₀=B∖{b}, invariant under T=span{t_x}.

Every regular planar direction U has T∩U=0: otherwise B₀ occupies at most eight U-cosets, B at most nine, too few to cover. Since B₀+A_x is T-periodic and b+A_x meets each T-coset in at most one point, it cannot fill an entire missing T-coset when T≠0. Therefore B₀ tiles all seven regular four-sets. Rank T≥3 is impossible: two 3-cosets or one 4-coset of B₀ form an affine4-flat, higher period dimension exceeds size16. If all regular fibres are planes take T=0 without assuming a common deletion.

## 3. Exact spectral certificate

For a nontrivial character c of D write F_x=Σ_{a∈A_x}(-1)^{c(a)} and F_0 for S, F_B for B. Necessary inequalities:
- |Σ_{unordered {x,x+d}} F_xF_{x+d}|≤4 for nonzero d;
- |F_BF_x|≤4 for seven size4 fibres;
- |F_BF_0|≤21.

Enumerating F_x∈{-4,-2,0,2,4}, F_0∈{1,3,5} (overall sign normalized), and odd |F_B|≤17 gives exactly 177 possible squared coefficient vectors. Replay independently regenerates these and matches the generic parent enumeration.

For any n-fibre, summed squares over 63 nontrivial characters equal 64n−n². Exact histograms in increasing allowed absolute coefficient order:
- 4-plane: (48,0,15); tetrahedron: (24,32,7).
- 5-set of affine rank3: (48,8,7); rank4: (40,20,3).

Replay derives each by normalizing an affine basis and enumerating the tiny residual sets, and derives the 168 affine permutations of H fixing label0. There are 20 canonical small-fibre type choices. Use nonnegative counts of the 177 patterns, imposing exact marginal histograms and Parseval. For B also impose fourth-moment bound Σ_all Bhat⁴≥64(3·17²−2·17), and at most one nontrivial magnitude17 (a 17-set has affine rank≥5). Six types are eliminated by exact integer duals.

For remaining types, refine by the linear XOR code C={ (c(t_x))_x : c∈D*}. Tetra coordinates have both parities, planar coordinates zero. Rank is 0 if all planar, else 1 or2. Enumerate every such code modulo type stabilizer. Each word occurs 64/|C| times among all characters, one fewer for zero among nontrivial chars. In squared patterns a tetra-coordinate bit is 1 iff F_x²=4. Filter patterns by chosen code and individual spectra, impose exact codeword counts.

If rank T=1, B₀ is the lift of an eight-set in D/T≅F₂⁵ of affine rank≥4 (rank3 excluded affine4-flat). Enumerate its exact histograms via normalized affine basis. If rank2, B₀ lifts a tetrahedral four-set in F₂⁴. At characters in T^⊥, absolute B₀ coefficients are |T| times quotient coefficients; off T^⊥ zero. Since B=B₀∪{b}, absolute B coefficients are one of the two neighboring magnitudes (or 1 when zero); grouped counts exact.

There are 124 refined branches not eliminated by the base certificates; 115 have exact integer duals. To verify an exclusion for equalities M^T v=b and inequalities U^T v≤u, v≥0, check y=(y_eq,y_ineq) with y_ineq≥0, every row of [M U] dot y≥0, yet (b,u)·y<0. This contradicts any nonnegative v.

**Replay:** python radius2/agent_nine0_profile17_replay.py (stdlib only; no solver). Data agent-nine0-profile17-cert.json. Runtime≈0.72s. Regenerates 177 character patterns, all type/code branches, exact quotient spectra and needed geometry, checks 6 base +115 refined integer duals. Exactly nine residual geometry cases:
- two all-plane branches;
- six rank-one T branches with 3 or4 tetrahedra sharing one XOR t, quotient-eight spectrum (22,0,8,0,1);
- one rank-one T branch with three tetrahedra, quotient-eight spectrum (19,0,12,0,0).

The certificate generation scripts are optional; neither LP feasibility nor floating-point output is used to prove exclusion. The remaining nine cases now follow analytically.

## 4. All planes impossible

Every pair of seven plane directions is disjoint off zero: an intersecting pair loses ≥8 reps (pair sum-size≤8) in its internal quotient direction, exceeding slack4.

For c≠0 let k be the count of annihilated regular directions. Put R_x=F_x/4∈{0,±1} on nonzero labels, R_0=0. Let f=F_0 normalized positive. For every d≠0:
|16 Σ_{unordered {x,x+d}} R_xR_{x+d}+4fR_d|≤4.
If f=1, regular unordered autocorrelation must vanish. Its Walsh-square identity gives k square, hence k∈{0,1,4}. For f=3 or5, unordered autocorrelation must equal −R_d. The ordered version away from0 is −2R_d, so Walsh gives Rhat²=k−2Rhat, hence (Rhat+1)²=k+1 and k∈{0,3}. Thus always k∈{0,1,3,4}. This per-character conclusion only requires regular F_x=0/±4, not planar fibres.

Each regular direction has 15 nontrivial annihilating characters; each pair spans4 and has three common nontrivial annihilators. If n_j counts chars with k=j then Σn_j=63, Σj n_j=105, ΣC(j,2)n_j=63. Thus n₃+2n₄=21, n₁=42+2n₄, forcing n₀+n₄=0. Every nontrivial c annihilates some regular plane. Since |F_BF_x|≤4 and B odd, |F_B|=1 for all such c. Parseval gives 17²+63=352≠64·17, contradiction.

## 5. Quotient-eight spectrum (22,0,8,0,1)

The replay checks all ten normalized affine-rank4/5 bases with this histogram; each has period rank1. Thus B₀ actually has period group P of rank2, although T rank1. Larger period rank excluded by no-affine4-flat. Quotient B₀/P is tetrahedral four-set. Denote its XOR s≠0 in D/P, let W5⊂D be preimage of its 3-dimensional affine direction, R⊂D preimage of line ⟨s⟩ (dimension3).

Regular A_x projects injectively to D/P and exactly tiles quotient tetrahedron. Its XOR s is a period of projected A_x by Fourier argument, making that projected four-set an affine2-plane containing direction s. Other direction outside W5/P since tetrahedron differences are all nonzero elements of W5/P except s. Hence in D/R≅F₂³ each A_x projects to a line with mass2 at each label, direction one of four outside hyperplane W5/R.

Restrict characters to R^⊥. Its unique nonzero w annihilating W5 kills none of the regular directions. The remaining six chars each kill exactly two of four line types; each pair occurs once. At these characters regular F_x∈{0,±4}. Thus the preceding per-character k bound forces every pair of type occupancies in {0,1,3,4}; complementary pair sums total7, so each3 or4. The only occupancies are (1,2,2,2).

Let x be the singleton type's H label. For each doubled type, the common annihilator of it and the singleton has k=3, hence |F_0|=3/5 and unordered regular autocorrelation −R_d. The three nonzero R labels (x plus that type's pair y,z) must satisfy x+y=z: for d=x the two other labels must contribute the required pair. Thus the double types correspond to three matched pairs {y,y+x}.

The three nontrivial characters annihilating singleton direction in D/R all have |F_0|≥3. Therefore projection of S to the 4-element quotient by that direction (mass5) is concentrated ≥4 in one class: Parseval gives Σcount²≥(25+3·9)/4=13. If max count≤3 only (3,2,0,0) attains13, but that has Walsh magnitude1. Contradiction.

Inspect d=x. In D/R, each of the three regular matched pairs has the same projected direction and contributes mass8 at both labels of a line. Special+singleton contributes ≥8 at both labels of main line. These four principal lines must be disjoint: overlap gives ≥16 on a quotient label of kernel size8, wasting ≥8>slack4. Thus they partition D/R. At most one remaining special point contributes mass2 at each label of another line parallel to singleton direction. Its intersection with each other regular line is at most one label (distinct directions). Hence each regular matched pair must tile one of its two output R-cosets exactly, losing at most two points in the other.

Each of the two projected labels in a regular line comes from a pair of points with difference p_i^0 or p_i^1 in s+P (choose any lift of s). Their XOR p_i^0+p_i^1 is 0 (planar) or common nonzero t (tetrahedral), by residual code branch. For matched pair i,j, each output R-coset is the union of two 2×2 sumsets. Equal participating shifts give size2; different shifts give an affine2-flat with precisely those two s+P vectors in its direction.

- One tetrahedron and one plane: plane's shifts coincide q, tetrahedron's differ. In each output coset either one product size2 (total≤6), or two size4 affine2-flats of distinct directions, which must intersect in at least two points within R3. Both labels lose≥2, impossible since at most one aided.
- Two tetrahedra with same t: lower shifts p,q. If p=q, same-side products both size2, total≤4; if p+q=t, opposite-side products both size2. Otherwise the two 2-flat directions in each output label differ (distinct s+P-member sets), so each loses≥2, again requiring aid in both labels.

Consequently every double-type pair consists of planes; at most singleton tetrahedral. All six residual branches have ≥3 tetrahedra, contradiction.

## 6. Quotient-eight spectrum (19,0,12,0,0)

Replay checks all ten normalized bases in this histogram: each is union of two affine2-planes with complementary directions U,V in common 4-space W4, lying in opposite W4-cosets of F₂⁵. Since T rank1, B₀/T is this union.

Projected regular A_x must tile the union exactly, hence lie wholly in one W4-coset. Otherwise two A_x points of opposite sides give U- and V-plane translates in SAME output coset, which necessarily intersect since U⊕V=W4. Thus every original regular A_x lies in an affine coset of the common preimage W5.

For each d, the three regular pairs each contribute their 16 raw pairs to a single W5-side; special pair contributes four times the split of S's five points. Each side needs32. Three regular pairs cannot occupy one side (other receives ≤20), so regular counts are16 and32. Special S must split at least4:1 between sides, with dominant contribution to side receiving16.

Define Boolean p on H using each regular fibre's W5-side and dominant side of S. Exactly two of the four unordered pairs for EVERY d≠0 then have differing parity. The sign function (-1)^p has autocorrelation zero at every nonzero shift on F₂³, requiring integer Walsh coefficients of squared magnitude8, impossible.

This excludes the last residual geometry case. All nine survivors impossible; together with exact finite duals, the complete profile is ruled out. ∎
