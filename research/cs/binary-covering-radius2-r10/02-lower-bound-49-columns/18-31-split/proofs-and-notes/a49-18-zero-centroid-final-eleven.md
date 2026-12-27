# Zero-centroid 18/31: reduced to eleven exact excess histograms

Conditional on an A49 difference basis and established cap13 / pair cap10. This is a partial branch narrowing, not a complete zero-centroid exclusion.

1. a49-18-rectangle-plane-obstruction.md restricts odd excess support to S18 or22. Exact normalized intersection patterns: an r-point X_g with r≤8 has one of finitely many multiplicity histograms computed by greedy affine-basis normalization (counts r2..8: 1,1,2,6,32,248,2960 affine-coordinate configurations). Use these as allowed per-vertex colored degrees of the rectangle graph, then exact necessary graphical-sequence tests (each multiplicity color and total distinct neighbors must be a simple graphic sequence; sum of vertex plane counts divisible by4). a49_rect_vertex_patterns.py reduces S18 240→85, S22 81→19, S26 eight→0 (independent closure of the earlier eight).
2. a49_rect_colored_planes.py then enumerates all possible heavy-edge color graphs for the pattern assignments, enforcing plane-cover equations and rejecting plane configurations whose XOR incidence span contains a weight2 relation (distinct shift positions would collide). Uses necessary unique-edge degree bounds, not full unique-edge realization. In 3.54s, no caps reached, S18 85→80 and S22 19→17; rejected cases exact.
3. For each of these 97 histograms, form signed Fourier type (x,y,u,v,w,z) = (Bhat,That,Shat,Dhat,Chat,ehat) on nontrivial characters. Normalize B centroid0 and T centroid0: x≡2 mod4, y≡3 mod4, u≡S mod4, with |x|+|y|≤13, z=xy, v=(xy−u)/2, w=(uy+x)/2. Magnitudes / parities bounded by corresponding masses. Each type gives a vector of necessary MacWilliams moment inequalities for five nonnegative integer multifamilies B,T,S,D,C, total degree≤3 (Krawtchouk polynomials count signed subset sums; summation over all characters yields nonnegative multiples of512). Impose exact Parseval from the histogram: B/T/S indicator norms, D² and e², S⋂D mass, and C(B)=S+D(S). These eight equalities use only physical counts. If S=18 and D outside S mass≤1, earlier square theorem directly excludes it (six cases).
4. a49_18_rect_farkas.py generated **80 exact integer Farkas vectors**: 63 for S18, 17 for S22. For each, nonnegative y for inequalities Ax≤b and unrestricted z for Fx=f satisfy every coefficient of yA+zF≥0, yet yb+zf<0. The solver proposes the vectors, but proof uses only integer replay. Certificates a49-18-rect-farkas-certificates.json. All 80 pass verify independently of SciPy. Hence S22 is entirely excluded; S18 only these eleven histograms (a49-18-rect-final-hists.json). Energy is150 or154. This is much stronger than previous single histogram constraints.
5. For every one of these eleven, add first moment of That at 0 with T(0)=0: Σ_nontriv y=−31. Eleven exact integer certs exclude it, so **0∈T** in all eleven after normalizing T centroid. Replay python a49_18_final_T0_cert.py --replay.
6. As 0∈T, e(B)=2·#{unordered B pairs whose difference lies in T}, hence even. Add Σ y=481 and the inequality e(B)≥2 (eight histograms) or≥4 (three histograms). Eleven integer certs exclude these. Replay python a49_18_final_eB_cert.py --replay. Consequently in eight histograms B is disjoint from the whole excess support, and in the other three e(B)≤2. In particular |B∩S|≤2, D(B)≤1 and possible nonzero overlaps very limited. B is nearly independent under nonzero T differences.

The eleven remaining histograms, written as positive e values:count:
1: {1:10,2:1,3:5,4:1,5:3}
2: {1:9,3:6,4:1,5:3}
3: {1:12,2:1,3:3,4:2,5:3}
4: {1:11,3:4,4:2,5:3}
5: {1:13,3:2,4:3,5:3}
6: {1:12,3:5,4:2,5:1,6:1}
7: {1:14,3:3,4:3,5:1,6:1}
8: {1:11,2:2,3:5,5:2,6:1}
9: {1:11,2:1,3:7,6:2}
10: {1:13,2:1,3:5,4:1,6:2}
11: {1:10,2:3,3:6,5:1,7:1}.
Only 2,4,5 may have e(B)=2; all others e(B)=0.

To replay integer Farkas set without solver:
 python - <<'PY'
 import a49_18_rect_farkas as m,json
 R=json.load(open('a49-18-rect-farkas-certificates.json'))
 for x in R:m.verify(x['S'],x['h'],x['cert'])
 print('verified',len(R))
 PY
 python a49_18_final_T0_cert.py --replay
 python a49_18_final_eB_cert.py --replay
The earlier graph/histogram generators are standard-library Python and fully reproducible. No LTS accepted proof or global lower bound beyond48 claimed.
