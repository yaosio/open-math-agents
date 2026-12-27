# Forced low-excess quotient structures for 49-point difference bases

Definitions: A⊂F2^10 contains 49 points and covers all1023 nonzero differences; m_g is unordered pair multiplicity. Total pairs1176, excess Σ(m_g−1)=153. A pair is unique iff m_g=1. At most306 pairs are nonunique because m≤2(m−1) for m≥2. Therefore unique-edge graph has ≥870 edges.

## Universal triangles and tetrahedra

At least C(49,3)−306*47=4042 triples have all three pair directions unique. Their affine direction K is 2D, and its three nonzero directions exhausted by those pairs. Therefore projection by K onto F2^8 has exactly one triple fiber and46 singleton fibers. Translate triple to quotient0. Singleton quotient support S size46 satisfies pair multiplicity r_S(g)≥1 when g∈S, ≥4 otherwise. Tight g∈S imposes exact kernel-label sum condition on the corresponding singleton triple (must supply missing tetra/triangle lift), and tight g∉S of four pair representations requires four lift differences distinct.

Stronger universal K4 follows Turan (root observation): 870>T_3(49)=800. A K4 all unique pair directions cannot be an affine plane, so K rank3. Translate tetra T={0,e1,e2,e3}; six pair directions exhausted, missing direction h=e1+e2+e3. All other fibers have size≤2, any double uses h (a size3 fiber has three distinct pair directions, impossible). Let t=m_h, s=45−2t. Quotient Q=F2^7 has heavy tetra4, t doubles, s singles. Tetra+double partitions K exactly (8 distinct lifts). Double-double pairs along common h give only2 distinct, not4. Thus P(q)=weighted cross pair count minus2 per DD pair must be≥8 for each nonzero q; ΣP=1170−t², L=Σ(P−8)=154−t².

Let X,Y be signed Walsh sums of the double/single quotient supports, W=4+2X+Y (heavy translated to quotient0). For nontriv χ of Q, transform of P gives (W²−2X²−61)/2, hence W²−2X²=45+2L−4j for j weighting excess R=P−8.

Full Walsh extension cosets of K characters have squared norms divided128:
* trivial K char: 61+2t;
* three nonzero chars annihilating h: 45+2t (tetra coefficient0);
* four chars nontrivial on h: 49−2t (tetra coefficient±2, doubles vanish).
First moment divided128 is signed Fourier coefficient of the quotient-zero fiber after global centroid translation (empty, singleton, double or tetra). Simple per-coset integer histogram feasibility explored in agent_a49_K4_qcounts.py remains broad; no exclusion claimed. Root handles sharper K4 per-coset work.

## Conditional K5 (root high-quadratic-weight argument)

If number b of nonunique directions ≤122, unique-edge graph has ≥1023−122=901>T_4(49)=900, hence unique K5. Root/core show this if cap11 plus sufficient excess energy. K5 necessarily affine basis of rank4 (a dependence of five points would contain even subset size4, contradict unique pairs). Take T={0,e1,e2,e3,e4}. The five missing directions h_i are four weight3 vectors and one weight4 vector: XOR of all five is0, and any two sum to a covered direction, hence sum-free. Other fibers size≤2 and doubles use one of five h_i. Let t_i=m_{h_i}≥1 (≤4 under cap11 conditional m≤4), t=Σt_i, s=44−2t. Quotient Q=F2^6 with heavy5, t doubles, s singles. Tetra/simplex+double gives10 distinct lifts because h_i missing; different-direction DD4, same-direction DD2. Define P subtracting2 per same-direction DD pair. P(q)≥16; ΣP=1166−Σt_i², L=158−Σt_i². Signed Walsh norm for nonzero χ on Q, W=5+2ΣX_i+Y, is W²−2ΣX_i²=353−2Σt_i²−4j for R=P−16.

For each K character the signs on h_i form an even parity vector of length5. Full extension coset squared norm divided64:
* trivial K char: 69+2t;
* five chars with exactly one positive sign on h_i (index i): 53−2t+4t_i; simplex coefficient magnitude3;
* ten chars with three positive signs on h_i (complement pair a,b): 45+2t−4(t_a+t_b); simplex coefficient magnitude1.

These exact formulas were used in agent_a49_K5_qcounts.py to test cap11 signed W, all t_i multisets1..4, first/second moments per coset, quadratic weights for restriction to 6D annihilator of K, required unbalanced cosets as affine subspace, Gauss signs as quadratic function, and full quadratic weight ≥512 (centroid absent) or≥544 (present). All t_i multisets retain some feasible relaxation; no contradiction from these constraints alone. Code and raw outputs retained.

## 18/31 cut exploratory moments

Conditional cap13, e excess46 with entries≤9 once m≤10 (root theorem). B18 even fiber, T31 odd normalized. Parity relation T*S=B^c over F2 for S=odd-excess support. |S| even≥18 (root earlier proof), XOR(S)=XOR(B). Ordinary T*S=1_{B^c}+2C for nonnegative multiplicities C total (31|S|−494)/2. Write e=S+2D, D mass(46−|S|)/2. For nontrivial chars x,y,u signed Walsh of B,T,S, v=(xy−u)/2 and w=(uy+x)/2 signed Walsh of D,C. This imposes exact sizes, parity, first/second moments of five related spectra, as well as MacWilliams inequalities for their joint evaluation code. LP explorations (agent_a49_18_parity_moments.py) remain feasible for small |S|; no exclusion. Simple mixed MacWilliams/Parseval with q-rank counts (agent_a49_18_moments.py, agent_a49_18_qrank.py) also feasible. No claim of 18/31 closure.

K5 further exact-type moment relaxation in agent_a49_K5_type_lp.py: each quotient nontriv character type (X_1,...,X_5,Y,W,j) has X_i in signed range ±t_i, Y signed range ±s, W=5+2ΣX_i+Y with |W|≤11, and j even in [0,L] from norm equation. Evenness follows modulo8 (t_i and X_i same parity => squares congruent mod4). First sums X_i,Y equal minus support sizes (heavy at quotient0, other supports exclude zero), squared sums via Parseval and pairwise mixed sums −n_i*n_j (disjoint supports). R character weights sum32L. All C(8,5)=56 sorted t_i multisets1..4 admit LP relaxation; no proof from this approach.
