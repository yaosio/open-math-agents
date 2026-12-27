# Single distance12 pair: fast exact quadratic rank perturbation

For p33 r0 q7..10, D=22−2q even and a=1. On first22 coefficients
x representing sum of oriented even row vectors, let ell_u(x)=
x_u+sum_i x_i (where x_22=0). Starting quadratic Q0 on base d16
graph (q_i=deg16 parity), adding one d12 edge uv changes the
quadratic exactly to Q0(x)+ell_u(x)ell_v(x). Indeed the linear
basis values flip at non-endpoints, as row q changes by
degree12+1; polar matrix perturbation is ell_u wedge ell_v.
This removes need for repeated full matrix elimination.

Independent helper's identity: choose symplectic S and radical R
of Q0, with rank r, Arf A on S, linear radical restriction rho.
Precompute for each vertex u the functional restriction b_u on R,
and dual p_u in S with B(p_u,x)=ell_u(x) for x in S.
Compute q_u=Q0(p_u), P_uv=B(p_u,p_v).
The rank of updated form is r+2 if b_u,b_v independent,
r if their restriction span has dimension1, and if both zero
then r−2 when P_uv=1, otherwise r.
For a linear functional l, quadratic Gauss sum
g(l)=sum_x (-1)^(Q0(x)+l(x)) vanishes unless l|R=rho,
and otherwise equals (-1)^(A+Q0(p_l))*2^(22−r/2).
Using identity (-1)^(ab)=[1+(-1)^a+(-1)^b−(-1)^(a+b)]/2,
updated Gauss sum = (g(0)+g(ell_u)+g(ell_v)−g(ell_u+ell_v))/2,
where Q0(p_u+p_v)=q_u+q_v+P_uv.

Rank>20 impossible; at rank20 the actual row span is full ambient
even space dim20 Arf1. Thus updated Gauss sum must be −4096
(Arf1 and q vanishes on radical). Rank<20 retained. For rank20,
recompute actual radical and test each of its three nonzero
relations, represented as an even subset S (replace by complement
if necessary, all23 rows sum0). Original XOR zero gives upper
21*(|S|²/4−(|S|/2 mod2)); lower 10*C(|S|,2)+6*internal d16
edges+2 if both d12 endpoints internal. Two-row null impossible.
No false pruning of rank<20.

The helper independently sampled 480 marked graphs, reducing
50,395 geometry-compatible (not d16/no common neighbor/not
co-C7) pairs to 3,897 using exact rank/Arf and norm (92.3%);
rank22 formula independently checked against direct elimination
on >2,000 placements, no discrepancy.

Full scan: 204718 marked triples ->164371 unique base graph types
(nauty shortg). 17,133,361 geometry compatible single d12 edges
->10,400,389 rank ->1,400,391 Gauss ->1,400,373 norm, in 4.709s.
All 870223 accepted rank20 Gauss tests directly checked for rank,
Arf and zero radical; 18 then fail norm. 125505 base graphs have
remaining placements, so not a complete exclusion. Further
independent replay needed before claiming all exclusions as a
certificate. Source t10_p33_a1_rank_update.cpp.
