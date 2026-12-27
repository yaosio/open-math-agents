# No 49-point difference basis with all nontrivial absolute Walsh coefficients ≤9

Ordinary exact proof, no Lean. This is conditional only on the spectral cap9, not an unconditional A49 nonexistence theorem.

Normalize centroid: because |A|=49 odd, translate by XOR A to get XOR0. Walsh signed coeff W_A(t)≡49 mod4=1 for every t. Under |W_A|≤9 nontrivial, therefore W∈{1,−3,5,−7,9}. The evaluation weights w(t)=(49−W)/2 are even. Define quadratic q(t)=w(t)/2 mod2 (polar form Σ_{a∈A} t(a)u(a)); q=1 exactly for W=−3,5. q lies on 10D ambient dual.

## 1. Exact five-type spectral enumeration

This proof uses parent's five-type enumeration a49_cap9_qdeg2.py. A slightly relaxed standalone copy agent_a49_cap9_replay.py uses the elementary pointwise multiplicity upper bound m_g≤12, hence e_g≤11, rather than assuming a stronger bound. Reproduces identical survivors (16 if centroid point 0 absent, 37 if present). The following constraints are necessary and exact:

- Let n_i be the five counts among1023 nontrivial t. Sum n=1023; Σ n_i W_i =1024·[0∈A]−49 by Fourier inversion at0; Σ n_i W_i²=1024·49−49² by Parseval. Choose n_1,n_2; solve remaining three exactly by interpolation and retain nonnegative integers.
- Global excess e_g=m_g−1 for g≠0, e_0=0, E=153. Nontrivial e Walsh coefficients F_i=(W_i²−47)/2. Since m≤12 (double-fiber argument t²−1≤E), E≤Σ e_g²≤11E. Use exact Parseval ∑ e²=(E²+Σ n_i F_i²)/1024.
- Form linear code by evaluating each character on A positions and on the multiset of e positions (label g repeated e_g times). Dimension10 since A spans whole ambient space. Its split MacWilliams coefficients in two blocks are nonnegative integers. For each i+j≤2, exact numerator

    binom(49,i)binom(153,j)+Σ n_l K_i((49−W_l)/2;49) K_j((153−F_l)/2;153)

must be nonnegative divisible by1024. The code's trivial coefficient contribution is as displayed.
- Quadratic q(t) weight n_{-3}+n_5 must belong to {0,256,384,448,480,496,512,528,544,576,640,768} (standard polar rank formula on dimension10).

Exact output of agent_a49_cap9_replay.py: 16 spectra survive when 0 absent, all qweight256 and n5≡8 mod16. 37 survive when 0 present, qweight256 or384, with n5≡8 mod16 in qweight256. These are integer relaxations only. Both cases are eliminated below.

## 2. qweight256 (hyperbolic rank2) impossible

Weight256 forces q rank2, zero on radical R dimension8. Its anisotropic characters comprise one coset u+R. Let Q=V/K with K=R^⊥ dimension2, |Q|256. Define integer signed fiber sum F(x)=Σ_{a∈A∩(x+K)} (-1)^u(a). Its Walsh transform over Q equals W_A(u+t), t∈R, hence values −3 or5. There are exactly n5 occurrences of5 among this anisotropic coset, all other frequencies −3. Parseval

    Σ_x F(x)^2 = [9(256−n5)+25n5]/256 = 9+n5/16

must be integer, requiring n5 divisible16. But exact enumeration returned n5≡8 mod16. Contradiction.

## 3. qweight384 (hyperbolic rank4) impossible by local energy

Weight384 forces q rank4, zero on radical R dimension6. K=R^⊥ dimension4, Q=V/K size64. The anisotropic characters of q on V*/R (identified with K*) are six cosets of R. In symplectic coordinates q(a,b,c,d)=ab+cd, the six anisotropic char representatives are U={3,7,11,12,13,14}. For every nonzero y∈K,

    |Σ_{u∈U} (-1)^u(y)|=2.

This follows either by direct 16-element check or factoring the Walsh transform of the hyperbolic rank4 quadratic into two 2D hyperbolic factors (nontrivial Walsh ±4; indicator q=1 has half that magnitude).

Subtract δ0 from A indicator to obtain signed function A'=1_A−δ0. If 0∈A this is 48-point subset; otherwise 49 positive points and one negative at0. Its Walsh coefficients are W_A−1. On each of six anisotropic cosets u+R these are −4 or4. Let F_u(x)=Σ_{a∈x+K} A'(a)(−1)^u(a) be signed fiber sums. Parseval over Q gives Σ_x F_u(x)^2=16 each, so combined six local energies total exactly96.

Unsigned signed mass n'_x=Σ_{a∈x+K}A'(a) has Walsh transform on R. For nonzero t∈R (q0), W_A'(t)∈{0,−8,8}; trivial coefficient48. Thus with z≤63 the number of magnitude8 frequencies,

    Σ_x (n'_x)^2=(2304+64z)/64=36+z≤99.

For each fiber x let L_x be the number of nonzero A' coefficients (each ±1) in fiber. Expand its six-character energy E_x=Σ_{u∈U} F_u(x)^2. Diagonal contributes6L_x; each distinct pair contributes at worst −4, because restriction u on K has character sum magnitude2 for any nonzero difference and signs A' are ±1. Therefore

    E_x ≥ 6L_x−4 binom(L_x,2) = 8L_x−2L_x².

If 0∈A, L_x=n'_x, sum L=48 and squares≤99. Hence total energy≥384−198=186, contradicting96.

If 0∉A, only origin fiber has negative coefficient (one at physical0), so L_x=n'_x except origin where L_0=n'_0+2. Then sum L=50, n'_0≤9 (square sum≤99), and

    Σ L_x² = Σ (n'_x)²+4n'_0+4 ≤139.

Total energy≥400−278=122, still exceeding96.

Thus rank4 qweight384 impossible regardless of centroid membership. Combined with rank2-q contradiction and exact enumeration, NO A49 with cap9 exists. To turn this into unconditional lower bound49 columns one must independently exclude all normalized cut sizes16/33,18/31,19/30,17/32 corresponding |W|=17,13,11,15. Since normalized all weights even, these are the only cases above9.
