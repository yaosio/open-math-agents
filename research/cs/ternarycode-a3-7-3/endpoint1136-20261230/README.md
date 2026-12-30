# Further global E3 endpoint excluded: upper 1136
2026-12-30 UTC. No full size100 witness or nonexistence proof.
Continuation of weighted-endpoint-20261230 (upper1137).
For target E3>=1137, all36 feasible diagonal-frequency patterns have
nonnegative maximum budget. Partial F7 group bound improves search:
each sign row has bits describing unequal signs for every edge. Rows
with equal signmask & unassigned-edge-mask have equal unknown quadratic
contribution; relax that contribution to an independent ternary shift
per group. With current q residue counts r0,r1,r2 in a group, min charge
over shifts is min(2r1+r2,2r2+r0,2r0+r1). Sum group minima; round up to
the fixed total residue 2 sum(diag) mod3. This is a safe lower bound.
Maintained q increments 2a when signs equal and a otherwise, negative
increment undoes. Actual full charge checked at leaf. V3 exhaustive
36 cases, zero caps, only3 feasible diagonal-count patterns. Source
independently audited, v2 triangle/four-charge solver had2 caps.
Exhaustive profile enumeration for the three eligible diag patterns
with 1137 budgets (7,0,0)93, (1,0,6)693, (1,6,0)753 gives exactly
one gauge-representative graph each; first witness all-zero offdiag
and switching symmetry preserves zeros, so all feasible forms diagonal.
Using actual B1 values and exact rational F1/F3/F4-based reconstruction
with increments3 in each Fourier charge, 63 budget cases give ten
histograms. Every full-support variance q=0, hence H7≡1 modλ³.
For any nonzero cubic residual on 7 signs, odd degree<=3 polynomial
has at least 2^(7−3)=16 nonzero sign rows (Walsh basis over F3;
standard induction on degree). At least8 conjugate pairs, cost>=6
each. Thus F7>0 below21 impossible: if g3 nonzero then F7>=48,
otherwise H7≡1 mod9 and a nonunit costs>=21. This excludes eight
small-positive F7 histograms. The remaining Q=0, F7=0,F3=9 histogram
is impossible: full H7=1 forces mixed cubics zero, so each support3
g3 linear; nonzero at least2 conjugate pairs costing6 each; otherwise
H3≡1mod9 nonunit≥21. Thus F3 cannot be9.
Last histogram E=(1137,1391,606,1656,160), diagonal one0 six2,
F=(270,1305,141,135,30852,1716,0), B1=11589.
Maximal B1 for this variance multiset forces one (27,36,37) marginal
type with q0 and six (26,37,37) q2. Centered n0=37 at q0 index0,
n0=26 elsewhere, all h_i=Σx_i/3≡0mod3. Full H7=1, mixed cubic
moments vanish (as in previous proof; diagonal trace0 suffices for
full H7≡1modλ³, even if individual diagonal Q values nonzero).
Let b_ij=Σ x_i 1_{x_j=0} mod3. Exact expansion of
2ω^{s_i x_i}=2−3x_i²+s_iδ x_i modλ⁴ gives linear coefficient
(3δ/2)(h_i−Σ_{j∈T\i}b_ij). Offdiag Q=0 gives pair terms≡0 modλ⁴.
For each 4-support containing0 and three of six, scalar constant≡1
mod9 (63+3*74 nonzero counts). There are20 such q0 supports;
the other15 q2 four-supports have baseline charge1 per conjugate
pair, total120. Extra F4=15<24 per nonzero linear q0 four-support,
and <21 per nonunit H≡1mod9. Hence g3=0 and H=1 on all20.
For each i among six, b_i0+b_ij+b_ik=0 for all pairs j,k among other
five; all b_ij among those five equal c_i and b_i0=c_i. For q0
triples among six scalar≡1 mod9; linear coefficient2c_i. Nonzero c_i
forces10 triples, each≥2 conjugate pairs×6=12; F3 baseline120 from
15 q1 supports containing0, extra21 insufficient. Hence all rows
i among six b_ij=0. On each six-only four-support, scalar constant
100−(3/2)*4*74≡−2 mod9, pair/cubic/linear vanish: H≡−2 mod9.
Normal H=−2 charge1; nonbaseline H=−2+9z, z≠0, |H|≥7 and
energy≥16 (excess15), equality only z=1,H=7. Thus F4=135 forces
EXACTLY one exceptional conjugate pair H=7 across 15 supports,
all other coefficients−2. For each four-support among six,
sum over16 sign coefficients ≡100−3*4*26+9Σ n_ij00≡4+9p mod27.
Normal sum−32 means p≡2mod3; exceptional sum−14 means p≡1.
Sum over15 supports: each of15 pair marginals appears six times,
LHS0 mod3, RHS14*2+1=29≡2, contradiction. Exact algebra and
finite computation independently audited. Global E3<=1136.
No further lower ceiling claimed here.
