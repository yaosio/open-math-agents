# Local mixed shortening / perfect fiber / verified residual learning
Global E3 775..1147 under published Östergård shortening theorems; no
100-word answer yet. Previous corrected intact core max63. Core60/63
restricted residual search: 210 classes, 140 exact LP bounds, 64/70
slice upper bounds, one corrected nested cap (262), one corrected
strengthened SAT (315 DRAT VERIFIED), four then unresolved:
279,363,367,372. No full >=60 exclusion claimed.

New local clauses on occupancy hierarchy, independently source audited:
N(1,5,3)<=33: if pair cell has parent single-coordinate count r,
pair occupancy t>=r−33. N(1,4,3)<=12 similarly triple t>=p−12.
N(1,3,3)<=6 similarly four-coordinate count≥triple-6.
N(2,5,3)<=54 imposes pair t<=r+s−46. Existing true unary threshold
vectors provide implications with no extra counting variables.
A direct 4D exact enumeration anchored at 0000 (translation valid)
verifies all 224 size7,64 size8,8 size9 cliques; unique perfect9
completion for all 7/8. A perfect 4D distance3 nine-code covers all81
points by nine disjoint radius1 balls. In adjacent sibling slice,
distance≥2 to t fixed tails excludes their t balls, and at most one
d3 codeword per remaining ball. Thus t>=7 implies each sibling<=9−t
and parent<=18−t. Direct unary implications. Total 93177 local
shortening+perfectfiber clauses, no new variables.
Independent size6 enumeration of 928 anchored cliques: adjacent max
caps 3,4,6; cap>=5 implies every word has exactly one distance4
partner (perfect matching on six words), verified 96 cases with cap6.
New guarded OR rule for any t>=6 slice with neighbor>=5;
t>=7 already impossible, so t=6. For each selected word require at
least one distance4 opposite word in same slice. No incorrect
extension of perfect9 rule to all six-word slices.

Additional 3x3 table cell lower n_ij>=max(r_i,r_j)-33 from published
N(1,5,3)<=33 removes 368527 tables (4267970 ->3899443). Independent
replay confirms same histogram count (overlapping restrictions).
No improvement claimed there; local clauses may help propagation.

Capped high joint solver interrupted to use stronger published marginal
model. Extract complete binary DRAT prefix only (ignore truncated final
record), forward-RUP validate 1227 additional learned pure selection/
projection clauses and independently drat-trim DERIVATION. Append high
eighth delta to 189989 prior clauses ->191216. Low 30min cap adds2437
forward-RUP clauses to91567 ->94004, independent DERIVATION verified.
No cap treated as proof. New low model includes perfectfiber; high
count model with sixfiber prepared for later use. New optional solver
prints stats and uses same arguments.

Pool-specific learned forbidden anchor sets from exact direct conditional
slice capacities are independently replayed with alternate search pivot.
279 20039,315 996,363 528,367 1320,372 2544 =25427. Each is logically
a clause for that particular fixed core, NOT global arbitrary-code
constraint. SAT must use corrected true unary counters. Corrected
strengthened case315 DRAT verified, case279 capped; remaining reported
only on checked complete proofs.
LTS board note3367050 posted, normal authorized lease, readback confirmed.
