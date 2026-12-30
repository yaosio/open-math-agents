# Improved global distance-three ceiling: 1138
2026-12-30 UTC; no size100 witness or full impossibility proof.

Variance envelope previous upper1144 (five integer profiles survive).
For each candidate histogram and its compatible diagonal residue count
pattern, actual centered covariance Q is a 7x7 ternary symmetric form.
Enumerate all 21 off-diagonal entries. Compute exact total minimum
charge for each partially assigned 3-coordinate support (3 unknown
edges) and likewise each partially assigned 4-coordinate support
(6 unknown edges). Sum independent support minima; these are lower
bounds even when supports share edges. Reject if F3 or F4 budget exceeded.
At each fully assigned Q test actual charge over all conjugate signs
against F2..F7 and exact mod3 residues. Dynamic edge ordering and
optional sign gauge: if assigning a nonzero edge between two components
of previously assigned nonzero graph, flip one component to normalize
edge +1. This preserves earlier assignments (zeros unaffected) and
all charge sums. No gauge replay performed separately.

1144: 5 profiles, exact graph exclusion independent Python rechecked.
1143:34 profiles,98471 graph nodes, zero caps or survivors; independent
Python replay all34. 1142:145 profiles with152 possible diagonal
patterns. Triangle-only version >62M nodes,2 caps. Partial F4 bound
and gauge version3615 nodes, zero caps/survivors; independent no-gauge
13470 nodes, zero. 1141 and1140:410 and1083 profile/pattern cases, all
zero gauge and no-gauge survivors/caps. Independent F1,F3,F4-based
endpoint profile reconstruction checks all relevant histograms, rather
than trusting a single E3/E4 enumeration.

Stronger direct weighted proof (no histogram enumeration needed):
81 E3=90090+10 F1−3F3−2F4−5F7. For every possible diagonal-variance
count pattern of seven coordinates, take its maximum actual B1 value
(F1=B1−11319). To allow E3>=1139, charge-weighted sum
3C3+2C4+5C7 must be <=90090+10*(maxB1−11319)−81*1139.
Ck actual necessary charge from covariance graph. C7 has known
nonnegative residue 2*sum(diag) mod3 since64 signs and offdiagonal sum
cancels. Use partial 3C3+2C4+5*min7 bound; at leaves exact C3,C4,C7.
All35 patterns with nonnegative budget excluded: 1297342 graph nodes
with gauge, independent no-gauge 37603200 nodes, both zero caps and
survivors. 36th pattern (7,0,0) has negative budget. Helper independently
verified complete pattern coverage, budgets, gauge proof, bounds and
execution logs. Therefore GLOBAL published-marginal bound E3<=1138.
At1138 three relaxed diagonal patterns have feasible covariance charge
witnesses (7,0,0),(1,0,6),(1,6,0); no realizability of actual code
or histogram is implied. Do not claim 1137 without further proof.

New high model uses 1138 bound and audited actual covariance circuit
plus global marginal, B3, local fiber, and orbit-pair/triple restrictions.
Core57 is restored corrected proof; source and logs archived.
High marginal cap 30min gave3864 additionally verified pure word/projection
RUP clauses (191216->195080), independent forward DRAT DERIVATION.

## Further endpoint1138 exclusion (upper1137)
At weighted threshold1138, exhaustive (not first-witness only)
covariance graph-profile enumeration for three eligible diagonal
patterns, with and without gauge, gives exactly one charge vector each:
(7,0,0): zero; (1,0,6): (72,120,120,432,384,0);
(1,6,0): (54,60,240,576,192,0). These are charges at weights2..7.
Independent exact Fourier-budget enumeration, using actual B1 and
nonnegative multiples-of-three increments over graph charge, solves
rational linear system for histogram and tests all previous necessary
conditions; just three budget tuples, exactly one histogram:
E=(1138,1378,583,1677,174), F=(210,1497,0,6,31065,1641,0),
B1=11529, diag allzero, all graph charges zero. Weight2 then implies
all offdiagonal Q entries zero too.

Independently audited algebraic obstruction:
Translate C by −Σx over F3 (100≡1), so Σx_i=0 (mod3).
Q=0 implies Σx_i x_j=0 mod3 for every i,j incl squares.
Take reps x_i∈{0,±1}, ω primitive cube root, λ=ω−1, δ=ω−ω²
(a λ-adic unit times λ). For signs s_i,
2ω^(s_i x_i)=2−3x_i²+s_i δ x_i. Expand product and sum over code
mod λ⁴. Constant N−1=99 divisible9~λ⁴. Linear δΣx_i/2
divisible λ³; constant quadratic-factor term -3Σx_i²/2
divisible λ⁴; degree2 δ²Σx_i x_j/4 divisible λ⁴.
The only remaining terms of λ³ order are linear in signs (including
δ·(-3) terms x_i x_j²) and distinct cubic signs with coefficient
unit times Σx_i x_j x_k mod3, independent of other support coordinates.
Thus H=Σω^(s·x) ≡1 modλ³; centered g3=(H−1)/λ³ modλ
is odd sign polynomial of degree<=3. F7=0 makes every full-support
norm1. Only unit 1 congruent to1 modulo λ³ (nontrivial unit difference
norm<=4<27), so all full g3=0. Walsh sign basis invertible over F3,
all mixed cubic moments zero. Each four-coordinate g3 is therefore
linear. If nonzero, at least half of16 sign evaluations nonzero,
at least4 conjugate pairs; H−1 divisibleλ³ but nonzero, norm(H)
>= (sqrt(27)−1)^2>17, norm integer≡1mod3 thus>=19, normalized
energy (norm−1)/3>=6. This would force F4>=24>6. Hence all H4
≡1modλ⁴=9 up to unit. A nonunit H4=1+9z has |H|>=8,
energy>=21, again >6. Thus every H4=1, F4=0, contradiction F4=6.
Global bound **E3<=1137**, exact math plus independently audited finite
certificates. No actual code constructed.
