# Exact 9D projection and parity lifting of a 7-hole near-code

A 50-point set projects along a nonzero direction g to a multiset Q in F2^9. A lift assigns one bit to each of the 50 entries. Every nonzero quotient difference must occur in at least two projected unordered pairs, and some double fiber must exist to cover g.

If a projected difference has exactly two pair occurrences, their tag XORs must differ. This is a linear equation over F2. If there are three or more occurrences, at least one of the later tag XORs differs from the first, a disjunction of linear equations. Two points in one fiber must receive opposite bits. Adding any affine function of the projected coordinates to all tags preserves every requirement, so ten independent augmented projected coordinates can be fixed to tag0.

For a near-code with missing directions H and original pair multiplicities r, an exact eligible projection direction g must satisfy r(g)>0 and r(h+g)>=2 for every h in H. This is also sufficient for quotient capacity. On the verified 7-hole seed agent-addopt-11-49code.json, only 2 of 1023 directions survive; 758 and 995. After exact Gaussian elimination and affine gauge, each has only four free tag bits. Neither has a valid lift. All direction checks went from 0.86s (naive recomputation and ungauged tag search) to 0.043s with capacity pruning and gauge, same two candidate projections.

We next enumerated all projected multisets up to three point replacements in those two quotient seeds. For each removal set, compute residual deficiencies. An added point a covers a deficiency d via retained elements at a+d. Pairs of additions can help at only their own mutual XOR. For two additions use 512-bit coverage intersections: any deficit not covered against retained points must equal the mutual XOR; then test actual multiplicities. For three additions, sort candidates by necessary individual weighted deficit coverage and prune whenever remaining upper bounds (including three possible new-new differences) cannot fill the deficits. For the final point calculate exact remaining deficits. Multiplicity at most two is mandatory for a legal binary lift. These are exact restrictions, not sampled searches.

Results:
- Single replacements: zero changed capacity-feasible projected sets for either direction.
- Two replacements: 1225 removal pairs each; 2035 and 2050 residual exact checks after bitset prefilter, 0.586s and 0.665s; zero and three distinct changed capacity-feasible projected sets.
- Three replacements: 19,600 removal triples each; 74,754 and 75,901 pair tests, then 57,821 and 96,511 final addition tests, 1.706 and 1.716s; 29 and 21 distinct changed projected sets (including smaller changes).
- Exact tag parity tests on the 50 three-neighbors: 43 linear contradictions, seven consistent (four with four free bits, three with six); full residual enumeration found no valid lift. All three of the two-neighbors likewise inconsistent.

The scoped result is an exact rejection of all these projected local replacement neighborhoods and all lifts of every candidate, not a global nonexistence theorem. The original 10D 7-hole near-code and its two directions were fixed; other near-code families may yield different projections. No large raw search is needed to replay this experiment.

Reproduction: compile quotient_tag_two.cpp and quotient_tag_three.cpp (g++ -O3 -std=c++17), then provide the two projected point lists proj-758.txt/proj-995.txt. Store outputs as proj-<g>-neighbors.txt and proj-<g>-neighbors3.txt. Run quotient_tag_replay.py in this directory. quotient_tag_neighbors.py and quotient_tag_lift.py implement the original single-swap and direct lift checks.
