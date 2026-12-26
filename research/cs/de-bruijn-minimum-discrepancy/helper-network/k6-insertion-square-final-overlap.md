# Independent audit of insertion-square pumping and final uniform exit

Let T be any binary word containing at least two 1s, T=0*1 0*1[01]*. The overlap-free K6 sole-zero square can be expanded to the tags (2,0/4,1/5,T), with paired x=(1,0,1,T), y=(3,0,1,T), using the same q-dependent switch table. The final free exits are V=(3,5,T,3); V1 replaces the first1 of T by4; V2 changes the head of V1 to2; H changes the last3 of V2 to0. This note independently checks the pumping and the H overlap omitted by the original deterministic language tests.

## Pumping and free contacts

Retain the first two ones in T as the N=5 base skeleton, deleting all other inserted coordinates. Every F-phase of the expanded word reduces to the corresponding base phase (cut before the next retained position) after deleting inserted coordinates, accounting for the register increment on the shifted prefix. The expanded actual histogram is the base histogram plus nonnegative contributions of inserted letters. Every augmented lower interval bound is preserved, and every upper interval bound and singleton cap increases by no less than the inserted total, hence is also preserved. The q-dependent square's two marked phases are at original positions1,2, so all insertions occur after the last mark and simply stretch ordinary register edges. The x/y pair marks and x/w compatible contacts at qN are also unaffected. The single combined permutation cycle is preserved by the same edge-subdivision argument, once disjoint full F-periods are established by the exact language-orbit tests.

The free contact from tag01 at phase1 edits its head0 to3, obtaining V with fixed constant star anchor3, depth4. All free witness arguments remain valid with arbitrary T: even when inserted zeros create additional present symbols, the previously missing-symbol witnesses use the retained ones, initial3 before5, and 5 before a retained1. The V→V1 edit at the first T-one (position 2+index(T,1)) rotates that position to the head and translates +2, exactly as the base contact. The second retained1 supplies the needed witness after this insertion. The following V1 head3→2 and V2 last3→0 contacts use translations +3 and +2 at their respective head rotations, and finish at uniform free H. All prescribed stage gaps remain as in the base certificate.

## Unique orientation and disjointness of H

Write H=(2,5,E,0), E=0*4 0*1[01]*. Any word in the candidate languages being cut and translated to H must have a cut head and next symbol of twisted cyclic difference +3, because the first two symbols of H are 2,5. If a cut occurs at position j, suffix is translated by q=2−h (h original cut head), and prefix increments and translates by q+1. The preceding original letter, if j>0, becomes the last letter of the candidate and must map to0. Each H word has unique symbols2,5,4, no3, and at least one1.

### Another H word

Possible +3 adjacent pairs are initial2→5; internal4→1 if immediate; and the twisted last0→head2+1=3. The initial cut gives q0 and literal equality. A cut at4 followed by1 uses q=−2: any remaining binary suffix after that next1 maps 0→4 or1→5, and final0 already supplies the sole4. Thus no further binary letters may remain before final0; regardless, shifted old second5 also maps to4, a duplicate. The twisted last0 cut uses q=2, and shifted old second5 maps to duplicate head2. So no nonzero cut matches. This proves H orientations are unique (and full periods) and H forms from distinct T are distinct, because the sole inserted4 marks the lost first T-one and the final0 can be removed deterministically.

### V, V1, V2

In V and V1 the initial pair3→5 has difference2, while V2's initial2→5 has difference3 but q0 leaves last3, not0. An internal4→1 (V1 or V2) cut has q=−2 and its preceding original symbol is 5 or0; after wrapping that preceding letter becomes final4 or5, not0. A last binary0→trailing3 cut has q=2; the shifted original second5 becomes duplicate head2 (and in V2 the old head2 becomes duplicate second5). No other pair has diff3: ordinary tail pairs have diff0,±1; head/marker pairs and twisted final3→head+1 cannot produce the required difference. Thus no match.

### Square tags (2,0/4,1/5,T)

An internal second4→third1 cut (only W10) has q=−2 and its preceding old head2 shifts to final1, not0. The twisted last0→head2+1 cut has q=2. If old second symbol is0 it shifts to forbidden3; if old third symbol is5 it shifts to duplicate head2. The remaining possibility still has at least two original T-ones shifted to4, duplicating the unique marker. All other pairs have diff≠3. Thus no match.

### Ordinary binary marker chart (s,T), s∈{1,2,3}, T binary containing0

The only initial +3 pair is 3→0; q=−1 maps the tail entirely to {5,0}, omitting mandatory4. A twisted last0→head3 cut for s=2 uses q=2, and shifted binary symbols become {3,4}, omitting mandatory1. A twisted last1→head4 cut for s=3 uses q=1, and shifted binary symbols become {2,3}, omitting mandatory4. There are no other +3 pairs. Thus H is disjoint from every ordinary marker orbit.

Combined with the existing exact language tests for the other insertion-square families, this proves cross-source disjointness and correct full periods for the entire ten-orbit gadget family. Independent finite replays sampled 60 T across N=5,6,7,10,20,50,100 (12 distinct samples at each N≥10), checked the complete 10KN permutation cycle, all safety and recurrence conditions, all free witnesses and prescribed colors, and found no cross-source orbit overlap within each length. The all-length argument above does not rely on these samples.
