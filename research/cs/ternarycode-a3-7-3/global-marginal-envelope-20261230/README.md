# Global shortening / Fourier marginal bound (2026-12-30 UTC)
There are 100 ternary length7 words at pair distance>=3 (hypothetically).
Let E_d count unordered pairs at distance d, and n_i(a) count words
whose symbol in coordinate i is a. Set M = sum over i,a of n_i(a)^2.
Each single-symbol shortening is a length6 ternary distance3 code of
size <=38. The two-symbol shortening retains one binary position and
six ternary positions; published N(1,6,3)<=74. Hence each symbol count
is 26..38 (only A3(6,3)<=38 gives 24..38). Each single-coordinate
sum-of-squares is 3334..3416 (with 24 minimum, 3464). The upper at
26..38 occurs in counts (26,36,38). Use exact published results:
P. R. J. Östergård, Classification of binary/ternary one-error-correcting
codes, Discrete Mathematics 223 (2000), 253–262, DOI
10.1016/S0012-365X(00)00017-0. Author's research page
https://users.aalto.fi/~pat/23.html; bound attribution in A. E. Brouwer's
mixed table https://aeb.win.tue.nl/codes/23codes.html.

For ternary characters, any character sum of 100 roots of unity has
squared norm >=1 since integer multiplicities a+b+c=100 cannot be equal.
For each k, T_k=100 K_k(0)+2 sum_d E_d K_k(d)>=K_k(0).
Define F_k=(T_k-K_k(0))/6>=0. Exact Fourier/Krawtchouk identity
  81 E3 = 5 M - 26600 - 3 F3 - 2 F4 - 5 F7.
M=700+2 sum_d (7-d)E_d.
Using only the one-coordinate cap 38: M<=7*3464 yields E3<=94640/81,
integer E3<=1168. With the published two-symbol cap 74:
M<=7*3416 yields E3<=92960/81, integer E3<=1147.
No stronger reported N(2,5,3)<=52 or Lyons marginal assumption required.
With conditional 30..37 counts one would get E3<=30310/27, integer1122;
this remains attributed/conditional, not used for unrestricted solver.
Pinned Lyons Gist sources have two logged exact implementations (93/93
seeds, agreeing 477733 orbit representatives) and positive52 witness;
source-level review good, full local replay not done (~1.5–2 hours serial).

Exact standalone arithmetic certificate verifies all multipliers.
Plugging published marginal constraints into the unconditional radial
atlas (with the correct nonzero Fourier baseline) yields global
E3 775..1147, E4 1260..1752, E5 481..1411, E6 959..1770,
E7 46..347; low branch E3 775..800, E4 1549..1752, E5 801..1181,
E6 1112..1468, E7 190..308. Every rational dual independently
checked with overflow-safe exact integer arithmetic over all205216
retained profiles. These use published code bounds, no unverified
Lyons computation.

Exact integer histogram count with sum4950, Krawtchouk baseline99,
F2+F3>=30, F6=0 or>=96, prior global joint cuts:
- old radial axes and E3<=1238: 1,803,853,945 tuples.
- new radial/marginal axes, E3<=1147 and marginal moment constraints:
  1,229,754,382 tuples, 574,099,563 fewer (~31.8%).
This counts integer distance histograms in a relaxation, NOT actual codes.
Low histogram before/new with correct baseline99 is 2,706,946 in both,
so not every tightened linear interval eliminates integer histograms.
The earlier baseline benchmark 4,097,152 used weaker baseline100.

The new high/low global masters include the one-coordinate occupancy
lower threshold 26, exact B1 interval11319..11606, stronger E intervals,
existing unconditional joint cuts, and orbit pair/strong triple caps.
Intact core bound63 is restored by corrected >=66 proof; do not use57.
