# Excluding all seven-fold overlaps in S30
For S30 after r≥8 exclusion, maximum r7 histograms have energy98–114, i.e. normalized polynomial slack at most16. The identity used in the S34 equality argument now gives
 sum_{u≠0}(x²−4*1_{x≡2 mod4})(y'−3)(y'+1)/512 ≤ energy−98,
with x,y aligned spectra and y' normalized T spectrum. Every summand is nonnegative. It follows that the same bound holds over the nonprincipal chars of any quotient, and in any refinement; the budget is shared by all such characters, not per type.

For an X7 intersection, W span has dim≤6, excess inside W at least48−|D_X|≥27. If dim≤3, this is at least41, hence xy≥36, and every nonprincipal quotient character has positive polynomial cost (zero-cost product cannot exceed30); quotient has at least63 nonprincipal characters, exceeding slack16. If dim4, |D_X|≤15 gives L33. If dim5/6 use L27. The exact quotient enumeration a49_X7_slack_quotient.cpp uses occupied basis normalization, computes x from B quotient, and enumerates normalized T centroid projection and y with cost sum≤16, then integer inverse Walsh and covering inequalities:
- d4: 2,324,784 B profiles, 299,431 with nonzero x, 3,201 y tuples, zero feasible in0.614s.
- d5: 170,544 B profiles, 53,416 filtered. Slack4: 5,853,544 y tuples→0; slack8:35,824,126→0; slack12:103,906,756→0; slack16:193,546,205→88 in6.09s. Every survivor has polynomial cost16, b0=t0=7 and e(W)=29.
- d6: 2,747 labeled profiles (basis normalized), 58 canonical GL(3,2) roots. Eight quotient cases remain after refining all seven omitted-vertex forms, with shared polynomial budget≤16 and parity/size of odd subsets; see a49_X7_simplex_slack_fast.cpp. A histogram-aware replay a49_X7_S30_histfit.cpp retains 7,8,5,5 root classes at slack4/8/12/16, all among the same eight.

For d5 survivors, e(W)=29 and X7 has minimum excess27 if Sidon, or at least30 with any repeated pair direction. Hence X7 Sidon, all 21 rectangle neighbors in W, and surplus at most2. At most one neighbor can be heavy, only r4, because r6 would require4 extra units above multiplicity2, r5 would require3. Slack16 in S30 permits the two r7 histograms [7,6,4,4,4] with26 r2 and [7,6,5,4] with28 r2. First requires at least14 heavy-heavy edges by degree, while r7 contributes≤1 and the other four heavy vertices contribute at most12. Second requires≥12, but r7 contributes≤1 and other three heavy vertices contribute≤6. Both contradict.

For d6 X7 is an affine simplex; its extra points are odd subsets of seven vertices of size3,5,7. Of the eight retained root cases:
- 8/9 origin fibres, allowed minority-extra counts (1,1),(1,2), e(W)=28. Sole extra B point is the all-seven subset; two T extras must cover all seven coordinate indices and be distinct from B. Exhaustive 210 allowable placements have local excess≥33>28.
- Two 8/8 cases, rows (0,1),(1,1) or (1,0),(1,1), e(W)=28. One extra must be all-seven, the other size3 or5 and distinct. Exact 56 placements in each have local excess30>28.
- Three 8/8 cases rows (1,1) force both extra points to coincide (all-seven), contradicting X7 exactly.
- One 9/7 case row (2,0) and one 10/7 row (3,0) require two or three distinct all-seven points, impossible.
Local exact checker a49_X7_S30_local_replay.py confirms all eight. Thus every r7 S30 histogram (including energy98 by the earlier general result) is excluded. Other S30 histograms r≤6, and other support sizes, remain.

Independent alternative exact quotient replay a49_X7_slack_independent.cpp orders basis fibre weights up to coordinate permutation and uses fast Walsh-Hadamard butterfly transforms rather than direct sums. Rank4: 217,105 filtered B, 2,986 y leaves, zero. Rank5: 23,652 filtered B, 88,385,347 y leaves, 64 valid (different redundancy), all exactly the same (b0,t0,e(W),cost)=(7,7,29,16). Total under5s. This independently reproduces the needed quotient conclusions.
