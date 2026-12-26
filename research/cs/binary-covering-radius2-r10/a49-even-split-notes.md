# 49-point basis, even-side hyperplane cuts 18/31 and 20/29

For a cut with B even sized and T odd sized in the 9D hyperplane
group, ordinary convolution B*T=1+e, e>=0, total e=b*t-512.
Let S be the odd multiplicity support of e.

Modulo2, T*T=delta0 and T*1=1, giving T*S=B+1.
Thus |S| is even (total e even), and |S|*t>=512-b.

For 18/31, this gives |S|>=16, strengthened exactly to >=18:
if |S|=16 then ordinary T*S mass496 and odd support494 imply
T*S=1_{B^c}+2 delta_q for some single q. Any duplicate cross sum
q=t+s=t'+s' also gives a duplicate cross sum at q+h, h=t+t' !=0,
by crossed pairing. Thus duplicate locations cannot be confined
to q. Contradiction.

For 18/31 with XOR(B)=0, every nontrivial Walsh value x of B is
2 modulo4, while y for T is odd. Then x²>=4,y²>=1, hence
(xy)²>=x²+4y²−4. Ordinary Parseval with e mass46 gives

    sum e² >= [46²+(512*18−18²)+4(512*31−31²)−4*511]/512 =134.

If XOR(B)=s!=0, project e to f on the 8D quotient by s.
On its nontrivial characters the same inequality holds. Let
m_B(s),m_T(s) denote the within-fibre pair multiplicities.
Parseval gives sum f² >=130+2 m_B(s)+8 m_T(s).

For 20/29, total excess68 and parity support>=18; unlike 20/28
the odd factor has no zero Fourier values, so the exact
triply-even Fourier-support mechanism does not carry over.

Code-table bounds: [18,10] upper distance4, [31,10] upper12.
If the 18/31 cut exists and has both sides affinely spanning9
(as guaranteed conditional on no size16 cut), their affine
augmented codes must have some nontrivial Walsh magnitudes
>=10 and >=7 respectively. These do not contradict cross
capacity. See https://www.codetables.de/BKLC/BKLC.php?k=10&n=18&q=2
and https://www.codetables.de/BKLC/BKLC.php?k=10&n=31&q=2.

These restrictions are partial. No 18/31 or 20/29 impossibility
proof was established here.
