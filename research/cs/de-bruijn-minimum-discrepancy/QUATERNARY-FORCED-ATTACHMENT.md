# Explicit quaternary forced-orbit construction (ordinary proof; Lean formalization underway)

Let N>=9. The seven-orbit core, its depths, and safe cycle-joining rule are already kernel-checked. Let F shift a word left and append first letter plus 1 modulo 4. Its orbits correspond to cyclic difference words D=(a_last-a_0-1, a_0-a_1,...), up to cyclic rotation. For a noncore orbit, assign constant depth c. A one-letter increment e transforms the two incident differences by (-e,+e). Two noncore orbits of depths c,c' can be joined along such an edit when c-c'=e: rotate to make the edited coordinate the head, then translate the common letters to force head+1=c'. This is the abstract reachability criterion in QuaternaryFixed. Fixed safe depths on the full orbit graph allow a spanning tree to be joined using swaps (duplicate visits/edges are unnecessary). After covering all forced orbits, discard the fixed choices on the remaining free orbits; regular connectivity is proved separately in QUATERNARY-REGULAR-CONNECTIVITY.md.

## Forced and free orbits

Outside the pure orbit, nonfree means some phase has support within {0,1} or {1,2}. Translate/backshift it to its unique binary representative ending 0 and containing a 1 (Lean QuaternaryForced). Assign it depth3; all its phases are safe. Other noncore orbits are free, i.e. any depth is safe.

For these binary representatives, D has transition symbols 1 and 3 alternating whenever zeros are ignored, except for D0: if first letter is 1 then D0=2 and all remaining nonzeros alternate 1,3 beginning and ending 1; if first letter is 0 then D0=3 and the remaining nonzeros start 3, alternate, and end 1. In particular a forced orbit has at most one symbol2. The core's only binary representatives are 0^(N-2)10, 0^(N-3)100, 01^(N-2)0, 1^(N-1)0, as follows by applying F to the seven seed words and translating.

## Right-marker depth rule

For a free orbit with a representative of form binary except exactly one symbol 2 in a position j>0, last digit0, assign c=2 minus the binary digit immediately before the marker. If two such representatives occur, use lexicographically smaller. This gives a unique unambiguous assignment. Indeed suppose w,w' are such reps, w'=translate_q(F^r w), 0<=r<N. The last digit condition, if r>0, says q=3,2,1 when the cut's preceding digit is 0,1,2 respectively. q=3 maps the surviving original final zero to 3, impossible. q=2 forces suffix length <=2 (every binary digit becomes a nonbinary, except marker2 maps to zero), and every prefix digit before this cut must be 1 except possibly marker2, because adding 3 to a zero gives prohibited 3. The only case that keeps the new marker off the head is suffix [2,0], so w=1^(N-2)20 and w'=020^(N-2). q=1 forces prefix before marker to consist of zeros, at most one (they become 2, while ones would become 3), and marker must be off the head; the prefix is therefore exactly [0,2] and suffix is all zeros, giving inverse exceptional pair. For r=0, q=0 by the common last digit. Thus there is exactly one ambiguous pair, and its sparse representative 020^(N-2) has depth2. A head-marker rep with >=2 ones AND >=2 zeros cannot be orbit-equivalent to any right-marker rep by the same reasoning.

Such a right-marker word is free: if it came from a binary representative b ending0, r=0 gives q=0, impossible; r>0 and q=3 gives prohibited 3 at the original trailing 0; q=2 forces suffix length1, so the lone marker2 is at head and all remaining digits are 0, impossible. The right markers in the seven core are exactly 0^(N-2)20 and 1^(N-3)210; the head-marker reps are 20^(N-1), 20^(N-3)10. The right marker 0^(N-2)2 0 is length N; the other has N symbols too. They can be checked by inspecting the seven seed words and their cut positions. More generally, when cutting in a constant long initial plateau in a word 0^L u, the trailing zero condition imposes q=3 for 0<r<L, and leaves a prohibited 3 in the surviving plateau; only r=0 and r>=L require checking on the marker table.

For binary representative with adjacent 01 (not involving the last digit), use the local path
  01 [3] -> 02 [2] -> 12 [1] -> 10 [3].
The increments are +1,+1,+2 modulo4, matching consecutive depth differences. Internal words are right-marker words, so their colors are correct except when 12 is the ambiguous dense representative 1^(N-2)20, or one internal word is in the core. The sparse all-zero-except-marker core case 0^(N-2)20 occurs only for source binary 0^(N-2)10, itself core. The dense other core marker 1^(N-3)210 occurs only for source binary 1^(N-4)0110. The ambiguous dense marker occurs only for 1^(N-3)010. These two dense forced sources are attached by explicit boundary paths below. Every remaining binary word with an adjacent 01 can reach the lexicographically larger swapped word, or reaches a core binary orbit that is already joined. If the swapped endpoint lies in core we need not assert its constant depth; for such a case, instead start/stop at that core endpoint only if appropriate core depth. However this does not occur for noncore normalizing steps toward 1^w0^(N-w), except potentially weight1 or N-2: weight1 core reps have ones at N-2,N-3, and the swap moves ones left, so only already-core sources would reach them. Weight N-2 core rep has extra zero at index0 and the swap moves zero right, so no noncore source reaches it. Thus all noncore forced words reach either the canonical weight representative or an explicit dense exception, via safe fixed-depth paths.

## Three-period canonical-weight spine

Write B_w=1^w0^(N-w), 3<=w<=N-4. To join B_w and B_(w+1), use the representative F^-1(B_(w+1))=3 1^(w+1) 0^(N-w-2). Only positions (0,w,w+1) differ. The source triple is (1,0,0), target (3,1,1), both depth3. The internal triples and depths:
* w=0 mod3: (2,0,0):2, (2,1,0):1, (2,1,1):0.
* w=1 mod3: (1,3,0):0, (3,3,0):2, (3,3,1):1.
* w=2 mod3: (1,3,0):0, (1,3,1):3, (3,3,1):1.
All consecutive triples differ at one coordinate and their depth difference equals the increment. This is an explicit construction, not a search.

Their cyclic differences fall into exactly three families (zero runs between indicated blocks, indices are zero-based):
A: 11 at indices0,1 and isolated 1 at u=w,w+1,w+2; c=2,1,0 respectively. There are at least one zero on each side of the isolated1. The unique 11 run identifies rotation and u; w values in a residue class differ by 3 so these assignments never clash. A's one marker2 is at head and has >=2 zeros and >=2 ones; it is free and cannot be equivalent to any right-marker law word.
B: isolated 2 followed at distance v by consecutive 23, the rest zero. For w=1 mod3 there are v=w at c0 and v=w-1 at c2; for w=2 mod3 v=w at c0. Distances v are distinct by residues. Both blocks separated by zeros. B cannot have a right-marker2 rep: its marker must create one of ordered adjacent pairs 22,21,32,31 from prev/next binary, none present in B.
C: isolated2 followed at distance v by consecutive 221, rest zero. For w=1 mod3 v=w-1 at c1; for w=2 mod3 v=w at c3 and v=w-1 at c1. Distances use three disjoint residues. C cannot have a right-marker2 rep: absence of 3 mandates predecessor0, yielding 22 if following0 and 21 if following1. In the first case the edge immediately after the pair cannot be 1 because next digit0 has no binary down-transition (0 -> binary); in the second case the edge immediately before 21 cannot be 2 since prev0 is binary and even at position0 the twisted boundary is 3 (last0). Thus neither embeds in the run221. B and C have >=2 symbols2 so are not forced; A consists of three 1's so also not forced. The three types have distinct multisets. A and C have no matching core multiset; B has core g2's multiset but core g2 has one contiguous run223, while B has two separated nonzero runs. This verifies all internal orbit choices are free, noncore, compatible across weights and with the marker law. Fix those depths once for all weights. All middle weights attach once B_3 attaches.

## Finite symbolic boundary paths

For a string p below, interpret D as 0^(N-|p|) p (cyclic). The following are paths from a core-adjacent first orbit to specified force endpoints; number after colon is depth. Each adjacent change is a transfer (-e,+e) along successive cyclic D entries, e=previous depth minus next; optional rotation yields next representative.
* 21:3 (B1).
* 3233:1 -> 21233:3 -> 2122:2 -> 2032:1 -> 201:3 (B2).
* 111:0 -> 1132:2 -> 23132:0 -> 20032:1 -> 2001:3 (B3).
* 111:0 -> 102:3 (B_(N-2)).
* 31012:1 -> 13012:3 (exception 1^(N-4)0110).
* 31012:1 -> 33212:3 -> 2212:0 -> 1312:3 (exception 1^(N-3)010).
* B_(N-1) is core.

Transfer position j from end (index N-j, 1-based j) respectively:
  path2: 5,2,3,2; path3: 1,5,4,2; path4: 2; path5:5; path6:4,5,4.
Amount from depth difference; for path2 after second/fourth transfers rotate right one, for path3 after first rotate left one and after fourth rotate right one. These identities are verified just by changing two entries in the short suffix (or cyclic last/first), independent of N.

Core sources and target head: 2^N at depth0 -> head3 (g0); 0301^(N-3) at depth2 -> head1; 3 0^(N-2)3 at depth2 -> head1; 0^(N-3)100 at depth3 -> head2. They lie in the indexed core and give target difference suffixes 21,3233,111,31012, with target depth old head+1. Their source depth and ordinary successor are fixed by the explicit core template.

All internal suffixes are free by the binary nonzero criterion: they have at least two 2's, or have consecutive 1's or 3's in the nonzero sequence in a pattern not allowed for binary. They have no common orbit with core or spine (compare multiset and cyclic runs; 111 is contiguous while A has separated pair, 2032/20032 have 32 rather than 23, 2122/2212 are contiguous while C is separated). Their only right-marker representatives, with appropriate depths, are:
3233: 01^(N-3)20 (preceding1);
2122: 1020^(N-3) (preceding0);
2032: 1120^(N-3) (preceding1);
20032: 11120^(N-4) (preceding1);
31012: 1^(N-4)2110 (preceding1).
111 has only head markers (210^(N-2), 21^(N-2)0); 31012 also has a head marker 20^(N-4)100. Others have no marker rep. This table follows by reconstructing the initial 0 plateau from D, then considering r=0 or cut positions in its constant-length tail; cutting strictly inside the plateau makes an illegal 3. Compare exact word lengths, including the trailing zero. Therefore all boundary colors agree with right-marker law and spine, and all target endpoints have depth3. All are connected to the core; B_w for w3..N-3 follow the spine. Consequently every forced noncore orbit is connected under the fixed safe color assignment, without any exponential search.

This completes the ordinary quaternary construction together with regular connectivity for N>=9. Finite smaller N have exact witness constructions. This is not yet a Lean proof of the global attachment theorems; H4 also includes every alphabet k>4 and is not resolved. Scripts quaternary_structural_color.py, quaternary_boundary.py replay these explicit families, with independent whole orbit audits. 
