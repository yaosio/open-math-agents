# All polar-rank-four phases zero on radical excluded under cap13

Exact, independently audited ordinary argument. Balanced rank4 (nonzero restriction to the radical) still open. The global 48–50 column interval is unchanged.

## Local quotient and symmetry
For normalized A49 with |W|≤13, q=wt_A/2 mod2 is as before. If polar rank4 and q restricts to zero on its six-dimensional radical, the annihilator K has dimension4. On K* q is either hyperbolic (u0u1+u2u3) or elliptic (same plus u0+u1). Fix quotient V/K of size64. Let O=A∩K (origin mask), k=|O|, d_h=m_A(h) for nonzero h∈K, D=sum d_h. By cap10, 1≤d_h≤10, and each d_h is at least its within-O pair count. Parseval for p−δ0 gives 50+2D−2k≤(48²+63·64)/64=99, hence D≤24+k. Because D≥C(k,2), k≤8. Classify O under the entire finite orthogonal group of q (72 hyperbolic, 120 elliptic), acting by transposes of all linear dual automorphisms. It suffices to enumerate its 886 hyperbolic or 634 elliptic representatives with viable D bounds. Without any pruning the local multiplicity compositions give upper counts 12,666,804,550 and 9,153,659,146 respectively (even ignoring cap10).

## Early subspace pruning
For any subgroup J≤K of size b and character coset of J, suppose its trivial coset has q=0 everywhere, and a chosen nontrivial coset q=1 everywhere. Put M=1024/b. Let P,R be sums of d_h (nonzero h∈J) on the positive/negative signs of that character, and k_+,k_- counts of origin points in J of the two signs. Then, as in the individual four-lift proof and by direct expansion of the moment identities, the difference between the two sides of the necessary signed-pair inequality, divided by 4M, is

  G=4PR−2bP+24P−2bR+4R+3b a+b²−37b−72k_++12k_-+264,

where a is the number of +13 Walsh coefficients in the chosen anisotropic coset. Necessarily G≤0. For b16 and b8 respectively this is
  4(P−7)(R−2)−128−72k_++12k_-+48a ≤0,
  4(P−3)R+8P+32−72k_++12k_-+24a ≤0.

For partial assignments, P already at least b/2−1 and R≥b/2, and the polynomial part of each expression is nondecreasing in both. A valid lower bound on a is obtained from the nonnegativity of the −3 Walsh count. For b16 it is max(0,ceil((2(P−R)+6(k_+−k_-)−6)/3)), and b8 max(0,ceil((4(P−R)+12(k_+−k_-)−12)/3)). If the partial state has L unassigned excess units left under the D cap, replace P−R by P−R−L for a conservative lower bound. If G>0 even under these lower bounds, the whole subtree is impossible. Besides the full K, take each singular v≠0 of q on K*: J=v^⊥ size8 has a zero-phase radical coset, and a sign coset {u,u+v} both with q=1 supplies the b8 inequality. This is the key pruning improvement.

Exact direct histogram enumeration provides min/max fourth moments in each coset of K*, given signed occupancy norm and origin. At completed profiles use all size2,4,8,16 subgroup energy bounds as in a49-balanced-rank2-exclusion.md. Exact full run with no caps reached:
- elliptic: 1,200,888 branch nodes, 108,723 leaf profiles, 108,720 valid individual spectral histograms, 42,102 full-kernel reject, 66,535 smaller-kernel reject, **83 remain**.
- hyperbolic: 16,430,424 branch nodes, 1,044,095 leaf profiles, 1,004,228 spectral histograms, 453,740 full-kernel reject, 550,005 smaller-kernel reject, **483 remain**.
The matched first elliptic slice k≤4 goes from 161,344,322 nodes and17.94s without the extra size8 inequalities to 18,665 nodes and about0.006s with them, identical single survivor. The full optimized runs took0.26s and1.65s; both have explicit stop=0. Profiles are in rank4-{elliptic,hyperbolic}-profiles.txt.

## Exact third-moment closure
For each u∈K*, local signed origin value and norm fix first and second Fourier moments. The q=0 cosets have fixed counts of possible coefficients; q=1 cosets have one integer degree of freedom a=count(W=13), allowing an exact bounded list of (third,fourth) moment pairs. In addition to simultaneous energy inequalities above, impose triple-count bounds.

Let C_h count ordered triples of A summing to h∈K. By convolution Fourier inversion on V,
  1024 C_h = Σ_u χ_u(h) Σ_{v∈(V/K)*} W_A(u+v)^3.
Convolution with m and e=m−1 on nonzero differences gives C_h=98+47·1_A(h)+2(1_A*e)(h) ≥98+47·1_A(h). Also repeated-element triples contribute exactly145 when h∈O, else0. Distinct unordered triples with all points in O, or exactly one point in O and the other two in a common outside fibre, provide another lower bound:
 C_h ≥145·1_O(h)+6[t_O(h)+Σ_{x∈O,x≠h}(d_{h+x}−m_O(h+x))].
Here t_O counts distinct unordered triples and m_O unordered pairs of O. No overlap of the two classes. Thus every local profile must admit choices of exact histogram counts satisfying all energy inequalities and all 16 triple lower bounds at once.

a49_rank4_triple_moments.py expands third/fourth moments as affine functions of a, forms exact integer bounds and propagates linear inequalities. It excludes all566 final profiles, each at its root node (no branching). Independent a49_rank4_triple_independent.py enumerates tiny raw histogram domains directly, with no moment coefficient formulas, then removes any (third,fourth) pair that cannot satisfy each necessary inequality even with favorable choices in the other domains. It independently rejects all483+83, even without parity or branching. Both replays pass in seconds. Thus no hyperbolic or elliptic polar-rank4 phase zero on radical can occur.

Reproduction (C++17, Python3 standard library):
  g++ -O3 -std=c++17 a49_rank4_profiles.cpp -o /tmp/r4
  /tmp/r4 0 8 100000000 >rank4-hyperbolic-profiles.txt
  /tmp/r4 1 8 100000000 >rank4-elliptic-profiles.txt
  python a49_rank4_triple_moments.py
  python a49_rank4_triple_independent.py
Check generator stderr stop=0 for both, counts483 and83. Earlier slower and capped pilots are recorded separately for timing, not used as completeness evidence.
