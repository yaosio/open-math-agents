# If E3=776 then R<=7: further global profile restrictions

Previous independently proven E3>=776. Here we do NOT claim >=777 yet:
R=6,7 searches remain incomplete. This is a new restriction on a
hypothetical actual100. No code100 found or numerical size upper bound.

General marked supply inequalities: demand per axis
d_i=sum_a max(n_i(a)-33,0), all except one axis must be supplied
by useful high excess of its large sections. For a pair marginal
let r_ij be the sum over its nine entries of minimum possible cost
of splitting the entry among three nonnegative children. Each of
the five triple projections through pair (i,j) has R_T>=r_ij.
Writing D_out=sum demand over other five axes minus their largest,
D_out<=3R−10r_ij since these five projections contribute to just
one outside axis each. Thus r_ij<=floor((3R−D_out)/10).
Second rule: lower costs L_T imply residual axis demand
max(0,d_i−sum_{T contains i} L_T). Remaining cost R−sum L_T
can contribute at most once per axis and three total per unit.
Drop largest residual (one exception); sum others <=3 spare,
second-largest<=spare. Exact monotone relaxation. Use minimal demand
for each Fourier single type p across published symbol counts26..38;
safe even if multiple literal distributions. Both audited in source.
Equal sorted pair profile keys have equal outside multiset, so
pair-specific table cap reuse safe.

Complete original 776 high-range scans R12..24: only R12 p5^7
F2=60,F3=18,F6=102 and R15 p5^6,14 F2=42,F3=0,F6=120 survive.
R25/26 are impossible analytically because F2+F3>=30 and
15F2+8F3+5F6+108R=2850; R>=25 allows <240 remaining.
Original scanner has only five pair-table buckets; exploratory calls
at R25/26 segfaulted; do NOT use those logs as exclusions.
Owner-slack exact completed R8,9,10,11,12,15; R11 zero; surviving
R8/9 p5^7 F2=42 or45, R10 p5^7 F2=45 or48. R6/7 cap UNKNOWN.

All remaining R>=8 profiles mathematically contradicted:
- For p5^7, all pair f≡2 mod3 and >=2. Enumerated exact f2/f5/f8
  tables. Any positive pair split-cost r>=2 would use >=10 cost
  across five projections, and outside marked demand12 requires
  3R−20>=12, impossible R<=10. At most two positive-cost pairs:
  three distinct pairs each included in five triples have union
  at least12. f2 standard U (n00=12) has q=0,r=0; other f2
  r1,q nonzero. f5 r1,q=0 or r2 (excluded); f8 r0/r1 q nonzero
  or r2 (excluded). Hence nonzero Q graph in relevant F2<=48
  profiles has at most three edges. Direct independent sign
  enumeration with fixed diagonal omission-sum0 shows minimum
  F6 cost for one/two/three edges240/192/180. These exceed all
  relevant budgets for any such case (F2=42/45 at most2 edges,
  F2=48 R10 at most3, F6=114). Therefore q=0 and pair tables
  all standard U except one/two f5 r1 special edges. Exact local
  3x3x3 marked options and independent-triple DP with all standard,
  one special, two adjacent/disjoint specials: minimal cost to
  supply >=3 marked excess on six axes is at least12/13/13/13
  respectively. (13 sentinel means no feasible cost<=12.) All
  R8..10 impossible.
- R12 p5^7,F2=60: write f=2+3e, sum e=6. Triple F3_T/3>=
  (-sum e over its edges) mod3, total F3/3=6. All 230230 weak
  compositions tested exactly: only a single e6 or two e3 survive.
  Now each F3_T multiple9, at most2 positive. A special f20 or f11
  pair has at least4 triples with the other edges ordinary f2.
  Exact all pair tables and inverse Fourier prove no integer triple
  array with such a special edge and F3_T=0: 800/400 combinations.
  At least4 positive, contradiction.
- R15 p5^6,14,F2=42,F3=0: centered special counts(36,29,35)
  up to swapping nonzero symbols; other counts(36,32,32).
  All pair f2. F3_T=0 implies all centered triple-support
  characters equal1 (norm-one unit and phase congruence), inverse
  Fourier formula gives no integer triple marginal for any two
  normal axes and special one, all125 possible pair arrays.
  Independently reproduced, no cap.

Thus if an actual100 has E3=776, necessarily R=6 or7. Work to rule
those out continues. New exact local triple marginal profile atlas
R_T<=2, extended to3. Normalize anomalous t2/t5 cells by Hamming
isometry; for three anomalies, quotient the five labeled column
equality types and row permutations carrying anomaly occupancy labels.
Generate exact remaining 3/4 choices. Source independently audited.
R0 4692 partial keys EXACTLY equals earlier balanced table;
R1 36908, R2 156653, R3 480352 (54 normalized representatives,
43,567,290 literal normalized leaves). Keys include all 8 possible
subsets of known pair f/g features. If no key at cost<=k, true cost
>=k+1. Aggregate marked-supply-only DP tried on 1943 p profiles,
no extra exclusions; actual pair-key marked atlas is being investigated.
All ordinary exact proofs or stated heuristic/capped probes only.
