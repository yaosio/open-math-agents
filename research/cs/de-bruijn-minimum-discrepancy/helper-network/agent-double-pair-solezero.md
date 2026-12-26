# Uniform free exits for a sole-zero family at every K>=7, by two ordinary paired gadgets

This is a simpler alternative to q-dependent squares, including odd alphabets. It proves a broad local family, not complete forced-orbit coverage or global connection of every resulting uniform exit.

Set K>=7, a=K-5, A=a+2, C=a+3, D=a+4=K-1, d=a-1. Let T be any word over 1,...,a containing every positive ordinary symbol, at least two ones and at least two d's; if d=1 (K7) require at least three ones. Require at least one occurrence of d later than the first1 of T (automatic if d=1). All other ordering is arbitrary. Select the first1 of T and change it to0 to obtain T'; then select the first d after that changed position and change it to A to obtain T''. Every positive ordinary symbol is retained in T''.

The eight representative families are

    X = (a,0,T)
    Y = (A,0,T)
    W = (a+1,0,T)
    P = (D,T,A)
    Q = (1,T,A)
    R = (a+1,1,T')
    V = (a+1,C,T')
    U = (a+1,C,T'').

The original obstacle is that W is isolated from the free graph: any single edit to free must insert C between its head a+1 and its sole0, which are adjacent. Our second paired gadget moves that zero later without attempting an illegal constant-star assignment on a nonfree orbit.

## 1. Local compatible pair assembly

Use the standard paired construction on X,Y: at every translate q exchange the marked equal-tail successors at F^(qN) of X and Y; buffers on the postmark segments of X and Y are respectively

    ZX = ones-e_A+e_C,
    ZY = ones+e_A-e_C,

translated by q. Exact safety and transition recurrence were established in the original paired gadget proof. It gives one cycle if K odd, two parity components if K even. At marked X phase q the incoming buffer is translate_q(ones-e_(a+1)+e_A). The head edit a→a+1 transfers to uniform W; attach at q=0, and also q=1 when K even, merging its parity components.

Now use a second standard pair P,Q, at every translate q, with postmark segment reservoirs

    ZP = ones-e_1+e_2,
    ZQ = ones+e_1-e_2,

translated by q. The heads D and1 differ by2 cyclically, so the same two crossed transfer equations hold exactly (the generic two-head pair with base head D). Their safety does not need any particular order of T:

- On every postmark P-segment the shifted marker D+1=0 is present. An interval of length at least2 containing deficit1 but not surplus2 must include0, providing the missing actual count. The surplus singleton2 cannot exceed N because shifted marker0 and the last original A (or its shifted C at final phase) are distinct actual positions neither equal to2.
- On every postmark Q-segment the shifted head2 is present, directly restoring deficit2. The surplus singleton1 is safe because shifted marker2 and last original A (or C) are not1.
- Other singleton upper bounds hold since those two actual marker positions give distinct symbols, so no phase is constant. Complementation gives interval upper bounds.

At marked P phase q its incoming reservoir is translate_q(ones-e_0+e_1). W phase qN+1 has raw orientation translate_q(0,T,A). The equal-tail edit D→0 transfers to uniform W, so attach P/Q to the existing W component at q=0 (also q=1 when K even). Again one or both parity components merge as needed.

In Q, at the selected interior occurrence of1 (the first1 of T), its reservoir is still ZQ, since this is strictly after its mark and before the next. Edit that head1 to0. Transfer +e2-e1 gives uniform exactly. Pulling the edited word back to Q's raw orientation yields (1,T',A), which is F(R). Thus a same-tail contact attaches the uniform R orbit. R's sole0 is now later than position1, whereas position1 is a new1. Both W and R are nonconstant at every F phase: they contain the non-cyclically-consecutive letters a+1 and0, impossible in any twisted phase of a constant word. Hence their uniform reservoirs are safe.

## 2. Uniform free exit

Change R's position1 (new1) to C, producing V. After rotating position1 to head, transfer +e2-e_D gives the constant star with anchor2 and deficit D. The only missing letters A,D have witnesses a+1 before C and C before sole0. All B letters are retained because T originally had at least two ones. Thus V is free and its constant star is safe.

Change the chosen d=a-1 after sole0 to A=d+3, producing U. All B letters retained by hypothesis; U misses only D, whose ordered witness C before0 persists. Rotate edited d to head, then common translate +4. Old head d+4=a+3=C, new A+4≡1 modulo K, so transfer +e_D-e2 gives uniform. This attaches a constant uniform free U orbit.

All joins above between already compatible components preserve the transition recurrence even when a contact vertex has been used in another join: its reservoir plus the head-successor unit vector is unchanged by any previous successor swap. Perform joins only across different components.

## 3. Exact simultaneous disjointness of nonfree core families

First observe W,R and the F^-1 orientations of P,Q are

    W    = (a+1,0,T)
    R    = (a+1,1,T')
    Pbar = (a+1,D,T)
    Qbar = (a+1,1,T).

Each has unique head a+1, contains every positive ordinary letter, misses A,C, and may contain0 or D but not both. To map one such word to another by a twisted cut at raw head h, the common translation must be q=a+1-h. For h in 0,...,a-1, the symbol h+1 is present and forbidden in both portions: unshifted suffix via q would map to A, incremented prefix via q+1 would map to C. For h=a the same prohibition applies to h+1=a+1, which is the original head in its prefix. The only remaining possible nonzero cut is h=D in Pbar (its second position); translation -3 sends the positive1 in its suffix to C, forbidden. Thus only the original a+1 head at cut0 gives a chart orientation. Literal words and their source T are recoverable uniquely. W and R contain0, Pbar and Qbar do not; W has second0, R second1; Pbar second D, Qbar second1. This proves full F period KN and disjointness across all four chart types and sources.

Original X/Y have the previous maximal-head uniqueness proof with full B support and duplicated a in X, ensuring full periods and disjointness. They cannot map to the above four charts. For h<a, h+1 present is forbidden both portions by the same A/C rule. If h=a at original X head, q=1 duplicates target head a+1 from some a in T. If h=a in later X, original head in prefix maps to forbidden A. If h=a in later Y, original Y head A in prefix maps to D, so only Pbar could result. But Pbar second is D; a nonwrapped next raw letter would have to be C, absent in Y. In a wrapped cut at the final a, entire prefix shifts +2, and cannot supply target positive1 because its preimage D is absent in Y. Finally h=A at original Y head gives q=-1, translating T downward and losing the required positive a. These exhaust all symbols possible at cut. Hence the six nonfree orbit families are jointly disjoint.

They are genuinely nonfree: X,Y,W are known, P raw misses C with required A-before-D impossible since A last and D first; Q support 1,...,a,A omits several consecutive symbols; R misses A,C,D consecutive. V,U are free, hence cannot collide with any of them.

## 4. Free exit palette disjointness

V and U need not be uniquely oriented; any self-coincidence within the V family (respectively U family) is harmless because every V has the same constant star anchor2/deficit D (respectively every U is uniform). Shorter F periods are likewise harmless. Only V↔U overlap must be excluded.

Assume some V cut at raw symbol h translates to a U representative (head a+1, second C, unique0, unique A strictly after0, full positive support, missing D). The required translation is q=a+1-h.

- h=a+1: only literal cut0, impossible since V lacks A.
- h=C, its second position: q=-2 sends retained1 in suffix to forbidden D.
- h<=a-3 in B: h+1,h+3 present. The target second C requires the next raw suffix letter h+2 (a wrapped cut would leave h+1 in prefix, duplicating C). Therefore any h+1 in prefix would duplicate C; all h+1 occur in suffix and map to A. Missing D forces h+3 in prefix, which maps to0. Hence target A precedes target0, contradicting the prescribed inserted A after0.
- h=a-2: same argument forces h+1 into suffix mapping A; original head a+1=h+3 is in prefix and maps0, again contradicting the order.
- h=a-1: target second C requires raw next a+1, which occurs only at original head (not later suffix); a wrapped next original head maps D, forbidden.
- h=a: target second C requires raw next A, absent V; only wrapped cut remains, but positive d=a-1 occurs in its prefix and translates +2 to duplicate the unique target head a+1.

These are all possible cut heads in V; thus V/U orbits never coincide across any selected T. All prescribed local colors are globally consistent within this family.

For each source we may therefore form its core and attach its V/U orbit safely. If two source components share a V or U orbit of the same prescribed color, process a spanning tree of their contact graph to avoid redundant swaps. Every resulting component contains at least one uniform free U. **Global connectivity among all such components, and disjointness from unrelated earlier globally colored rich-chart families, remain open.**

## 5. Exact independent controls

- agent_verify_double_pair.py / agent-verify-double-pair.log: 240 actual arbitrary selected tails at K7,8,9,10,11,12,15,21 (345,336 states), each one cycle with exact safety and successor recurrence.
- agent_double_pair_overlap.py and widened agent_double_pair_after_overlap.py: exact bounded-marker stage overlap with per-symbol multiplicity obligations, no support masks or word-length cap. Zero incompatible or short-core phase coincidences in K7,9,11,13,15,21,31. The symbolic chart proof above is not limited to those cases.
- agent_odd_rectangle.py: separate exploratory six-orbit synchronized rectangle (three possible first-donor heads, two second-donor variants), all tested K7/K9 architecture paths hit discovery caps; no negative mathematical claim follows. The two-pair construction obviates that larger search for the ordered subclass.

Pointwise extension beyond the proved consistent palette: even if T has only one1, R moves it later while adding leading1. If some2 occurs after the moved0, edit inserted1→C: the newly missing1 has witness0 before2. Otherwise edit a2 before0 to C; retain another2 if repeated, or if a>=3 the newly missing2 has witness inserted1 before existing3. For K7 and N>=5 with sole1, enough twos exist for the duplicate case. Thus the auxiliary pair moves **every** full-positive-support sole-zero word at these lengths to a uniform R with some free neighbor. An adaptive coherent palette and uniform exit theorem for those additional cases still needs proof.

## 6. Remove the ordering restriction by a reverse-order exit

The preceding direct exit uses one d after the moved first1. If no such d exists, then all d are before the original first1; this case only occurs when d!=1, i.e. K>=8. In V change the first d to a+1 instead. The letter d is retained by duplication. This yields H with a second a+1 (before the sole0), while the original head also remains a+1. It is free because both missing A,D keep the same witnesses. The edit difference is +2, so the reservoir is star(anchor2,depth1). At the selected coordinate rotate to head and translate +4; the transfer is +e_D-e_1.

Next change H's original head a+1 to A. The extra a+1 in the tail remains, so all B letters plus a+1,A,C are present and only D missing, witnessed by C before0. The edit difference +1 returns to uniform on the resulting J. At the head use translation +4 for transfer +e_1-e_2.

Thus all T with full positive ordinary support, at least two ones and at least two d's (at least three ones for K7), now have a local uniform exit. If a d lies after the first1 use the direct V→U route, otherwise use V→H→J. No ordering restriction remains.

### Cross-palette disjointness of the reverse-order family

The six nonfree families remain unchanged and disjoint across all T. Shared V orbits are identically colored, as are shared U/J uniform orbits and shared H orbits (star anchor2/depth1). Only distinct-color overlaps V/H, U/H, J/V, J/H need additionally be excluded. Compare H→V/U and J→V/H, respectively. The target head is always a+1, its second C is unique, D absent, and it contains every B letter. V has no A and unique a+1, U has unique A after0 and unique a+1, H has no A and two copies of a+1 (extra one before0). Source H has head a+1, source J head A; both have second C and the extra a+1 in the replaced *first* d position before0.

Analyze cut head h in the source:
- h<=a-2: target second C requires next suffix raw h+2, and all h+1 must lie in suffix (in prefix it would duplicate C), so target A occurs in suffix. This contradicts target V/H missing A. If target U, then h+3 is forced into prefix by missing D and maps to0, so A precedes0; for h=a-2, h+3=a+1 and the same argument applies to the source's a+1 marker. Thus target U also impossible. A wrapped cut would leave h+1 solely in prefix, yielding the same duplicate-C/A contradiction.
- h=a-1=d: target second C requires raw next a+1. The extra a+1 replaced the first d, so no d occurs earlier immediately before that marker; the source's original head cannot be next nonwrapped. Wrapped original H/J heads translate to D/0 respectively, not C.
- h=a: target second C would need raw next A, absent except original J head; if wrapped from J its head maps D, not C. Wrapped H head maps C, but a retained d in prefix maps a+1, duplicating the unique head of target V/U. Thus impossible.
- h=C: translation -2 sends retained1 in suffix to forbidden D.
- h=a+1: additional marker lies after unique second C and before sole0, so with translation zero cannot have C next or wrap. Literal zero cut on H disagrees with target V/U.
- h=A (source J original head): translation -1 sends sole0 to forbidden D.

These exhaust source support. Therefore no different-color overlap is possible. The original V↔U exclusion remains valid for the direct-order family, and shared same-color free orbits can be merged without contradiction. This proof is symbolic in K, with no finite alphabet or length condition.

Exact marker-stage overlap audits of forward and reverse families jointly found zero incompatible conflicts at K8,9,11,15,21 (agent_double_pair_reverse_overlap.py / log). Independent actual replays of the reverse-order family at K8,9,11,15 passed all 120 selected tails, 159,273 explicit states, each construction one cycle with exact successor/reservoir safety (agent_verify_double_pair_reverse.py / log).
