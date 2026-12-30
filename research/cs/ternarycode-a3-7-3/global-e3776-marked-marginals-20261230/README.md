# Unconditional new lower bound E3 >= 776 for a hypothetical 100-code

Let C be any 100-word ternary length-seven distance-at-least-three code.
E3 is its count of unordered distance-three pairs. The original target
remains open: no actual100, no global numerical upper on code size.
Previous independently verified bounds E3>=775, R>=6, F6=0 or F6>=96,
where R=B3-4830 and B3 is triple marginal pair moment. Proven
marked-section crossing: all but at most one coordinate axis i, any
section symbol of occupancy n>=34 has total high-cell excess
sum_{T contains i, y_i=a} max(0,t_T(y)-4) >= n-33.

The exact previously audited pair-marginal Fourier/trace enumeration
is rerun only for E3=775 and R=6..22 (R>=6 already settled; identity
15F2+8F3+5F6+108R=405*775-311430=2445 forces R<=22).
All runs completed with no cap. R8..22 have no surviving aggregate
profiles. R6 and R7 two each, all p_i=5, i.e. centered single marginal
n(0,1,2)=(36,32,32). The four (R,F2,F3,F6) are:
(6,42,54,147), (6,45,39,162), (7,42,63,111), (7,45,48,126).
A PAIR SURVIVOR line gives one matrix assignment only, not uniqueness
of all underlying pair configurations; the following proof excludes
every compatible pair configuration for each surviving aggregate.

For all centered single marginals (36,32,32), each two-coordinate
pair table has f=(9 sum n_ab^2 -10068)/6, where f≡2 mod3, f>=2.
Independent exact 3x3 table enumeration: five possibilities with f2,
six with f5. Thus F2=42 forces all f2, F2=45 exactly one f5, others f2.
The unique standard f2 table U is
 12 12 12
 12 10 10
 12 10 10.
Every other f2 and every f5 has n00>=13. Any two-coordinate cell
>=13 forces a high triple cell in every one of the five distinct
triple projections extending that coordinate pair. Let S=sum of
their costs R_T, so S>=5. Outside those two axes five marked sections
remain; at least four must have marked high excess>=3 by the
all-but-one crossing theorem. Thus their total demand is >=12.
Supply is at most S+3(R-S) because each triple extending the pair
includes just one outside axis, all others at most three, and high
excess <= triple cost. For R<=7, this is <=11, contradiction.
This rules out F2=45 and any nonstandard f2 pair tables.

So all pairs equal U. Enumerate exact 3x3x3 integer table with all
three pair marginals U and R_T<=7. Independent four-free-entry slice
replay (103 possible first slices, 133 each other) proves R_T=0
only balanced, no cost1 or2, and all cost3 tables have marked
high excess (2,2,2). For R<=7 there are at most two nonzero triple
projections. To cover the six required marked axes these must be
exactly two disjoint triples, and at least one has cost3. Its three
axes each get only2 marked high excess (at most one exception allowed),
contradiction. Therefore every E3=775 aggregate profile is impossible.
Combined with E3>=775, **any hypothetical 100-word code has E3>=776**.

Independent helper audited all four aggregate outcomes, the earlier
zcount restriction for R<15 (every omitted p type absent in balanced
r0 tables forces all 15 triples containing its axis positive), p5
uniqueness, exact local pair and triple table replay, and the final
marked-supply contradictions. C++ and independent Python local
enumerations agree. All claims ordinary exact mathematics/computation,
not Lean/LTS accepted.

Reproduce the profile runs in original source directory with
g++ -O3 -std=c++17 exact_marginal_profiles_trace_range.cpp then
./program 775 96 balanced R R (R6..22; R12..22 can be one run).
Reuse the earlier archive trace-torus-cost, quadratic-torus-cost,
pair-marginal-zerozero tables and balanced-triple-patterns exactly;
these were independently checked in their earlier archives. R>=6
and marked crossing proof from prior R5 and Astra archives.
Supplemental local verifier needs no solver; run
python verify_e3775_marked_pair_elimination.py.
