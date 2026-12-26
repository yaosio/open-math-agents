# Exact K6 sparse-square vs ordinary binary-marker orbit audit

All lengths N≥5. Labels I = original sole-zero square; II = original unique-one square; III = overlap-free replacement sole-zero square. Ordinary charts x=(1,T), y=(3,T), w=(2,T), T over {0,1} containing 0; their associated source is x=(1,T). Constant-tail T=1^(N−1) is separately recorded below because it is not in the nonconstant chart.

## Complete exact classification

| Gadget orbit | Ordinary orientation | Associated binary source | Interpretation |
|---|---|---|---|
| I.X | x=1 0 1^(N−2) | 1 0 1^(N−2) | intended |
| I.Y | y=3 0 1^(N−2) | 1 0 1^(N−2) | intended |
| I.W00 | w=2 0 1^(N−2) | 1 0 1^(N−2) | intended |
| I.W01 | w=2 0 1 0 1^(N−4) | **1 0 1 0 1^(N−4)** | extra ordinary source whose marker orbit is occupied |
| II.X | x=1 0^(N−1) | 1 0^(N−1) | intended |
| II.Y | y=3 0^(N−1) | 1 0^(N−1) | intended |
| II.W00 | w=2 0^(N−1) | 1 0^(N−1) | intended |
| II.W10 | w=2 1 0^(N−2) | **1 1 0^(N−2)** | extra ordinary source whose marker orbit is occupied |
| III.X | x=1 0 1^(N−2) | 1 0 1^(N−2) | intended |
| III.Y | y=3 0 1^(N−2) | 1 0 1^(N−2) | intended |
| III.W00 | w=2 0 1^(N−2) | 1 0 1^(N−2) | intended |

No other sparse marker or side/free exit orbit contains ANY such ordinary orientation. Additionally II.W00 translated +1 produces y=3 1^(N−1), and II.X translated +1 gives w=2 1^(N−1); these correspond to excluded constant binary source 1^N. No nonzero cut yields any x/y/w hit for the templates.

Thus replacing I with III removes its extra source exception completely. Unless the unique-one gadget also changes, the source 11 0^(N−2) still requires a separate path: ordinary w cannot be blindly colored uniform there. Core agent independently found its ordinary marked x/y pair cannot attach via the fixed old w phases in the N=5 finite architecture.

## Exact proof method

Every fixed-pump representative is A · b^m · B, m=N−|A|−|B|≥1, with fixed A,B,b. A twisted phase is translated suffix plus incremented translated prefix. All cuts at fixed positions in A,B are finite; pump cuts split its run into prefix length v, cut head and suffix length u, satisfying u,v≥0 and 1+u+v=m. Enumerate four cases according as u,v vanish or are positive, excluding cases violating the minimum m. For any target head h∈{1,2,3}, translation q is forced by the cut head. All tail runs must lie in {0,1}. Presence or absence of each run is exact in each case, so membership no longer depends on its unbounded length. This enumerates all possible cut patterns symbolically, not merely tested lengths. The script agent_special_sparse_chart.py implements this finite support-language calculation, output agent-special-sparse-chart.json. Finite controls separately tested N=5,6,7,10,20.

The canonical ordinary x chart is unique when T contains 0: a cut at 0 translated to head1 requires original 1 forbidden in both parts, impossible; a cut at 1 after an earlier 1 puts a 2 in shifted prefix, forbidden. Only original head1 survives.

## Confirmed cross-gadget collision introduced by replacement III at N=5

Original I and II are mutually disjoint for every N≥5, including internal side orbits. III is internally disjoint and avoids extra ordinary markers, but has one cross-orbit issue with II:

    III.V2 = (2,5,4,1^(N−4),3)
    II.W11 = (2,1,4,0^(N−3)).

They have the identical primitive nonzero twisted-difference sequence (1,3,4,3). Their intervening zero-count vectors are respectively

    (0, N−5, 1, 0)
    (0, 0, N−4, 0).

These coincide iff N=5. At N=5 explicitly rotate III.V2 by one F step then translate +3 to obtain II.W11=(2,1,4,0,0). Old II exact replay assigns that state buffer (1,1,0,2,1,1), whereas III star(3,0) prescribes (0,1,1,2,1,1), incompatible. This is a real global integration blocker if both gadgets are used at N=5. All other III/II cross pairs disjoint; for N≥6 all pairs disjoint. Large-order theorem can simply retain cutoff N≥6 and separately handle N=5.

Affine signatures computed directly from symbolic run lengths with one coefficient on the pump: internal pump adds zeros; fixed nonzero cyclic sequence is primitive, so its canonical rotation uniquely aligns all zero lengths. Each candidate collision reduces to a system of affine equations in z=N−5≥0, solved exactly. No assumption based on finite samples.
