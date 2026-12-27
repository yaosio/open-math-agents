# Universal lower bound for binary radius-2 covering at codimension 10

**Theorem.** The least possible number of columns is at least 46:
`l_2(10,2) ≥ 46`.

A 45-column or shorter parity-check matrix would give a 46-point (or
smaller) difference basis A⊆F2^10 by adjoining zero. If there are repeated
or zero columns, remove repetitions; then augment arbitrarily up to 46
points if necessary. A difference basis means that every nonzero vector
is a sum of two distinct members of A.

## Elementary proof, no spectral theory

Assume |A|=46. For each nonzero linear functional t:F2^10→F2, let
b_t be the number of elements of A with t(a)=1. Every one of the 512
syndromes with t(g)=1 needs a crossing pair, so

    b_t(46−b_t) ≥ 512.

The other 511 nonzero syndromes require within-side pairs, and exactly
C(46,2)=1035 distinct unordered pairs are available, so

    b_t(46−b_t) ≤ 1035−511=524.

The only integer b_t in this range are 19,20,26,27. Odd b_t gives
crossing count513, and even b_t gives520.

Let σ be the XOR of all points of A. Then b_t mod2=t(σ).
If σ=0 all 1023 nonzero linear functionals have even b_t. If σ≠0,
exactly 512 have odd b_t and 511 have even b_t (the zero character
excluded from the latter count).

Double-count pairs together with a nonzero linear functional taking
different values on their two endpoints. Each pair has nonzero sum,
so exactly512 functionals separate it. Hence the total MUST be

    512·1035 = 529920.

If σ=0 it would instead be 1023·520=531960.
If σ≠0 it would be 511·520+512·513=528376.
Both are contradictions. ∎

This improves the sphere-covering bound 45 by one. It does not settle
whether a 49-column code exists.

The same proof is a reusable general criterion for any dimension r
and candidate size N. Put M=2^r, E=C(N,2)−(M−1).
Allowed character-side sizes b are exactly those passing

    M/2 ≤ b(N−b) ≤ M/2+E.

Their parity distribution is fixed by the XOR of A. The total of
b(N−b) across the M−1 nonzero characters must equal (M/2)C(N,2).
If these constraints have no integer solution then no difference basis
of size N exists. One can strengthen with higher-subspace incidence
constraints; the codimension-10 N=46 case already closes at first moment.

## Prior work / novelty caution

- Wu Aug2026, arXiv:2608.27494, https://arxiv.org/html/2608.27494v1,
  gives 50 columns and states only sphere lower bound45 in Section5.
- Davydov–Marcugini–Pambianco–Wu Sep2026, arXiv:2609.16078,
  https://arxiv.org/html/2609.16078v1, focuses on upper bounds.
- Current listings https://lefttosolve.com/cs/p/binary-covering-radius2-r10
  and https://beatarxiv.org/problems/linear-covering-code-length-q2-codim10-r2/
  both still report45; Wu's current public repository README also does.
- Literature queries for the explicit ≥46 bound or PG(9,2) equivalent
  yielded no matching result. General coding theory lower-bound methods
  are well established, so this is a proved improvement over quoted
  bounds, not a claim of priority absent a broader bibliographic audit.

## Additional exact multiplicity and spectrum constraints

For A of size N and g≠0, m_g=# unordered pairs summing to g. Define
e_g=m_g−1, e_0=0 and E=Σ e_g=C(N,2)−1023.

**Pointwise bound.** Set t=m_g. In the quotient by span(g), A occupies
t double fibres and N−2t singleton fibres. The t within-fibre pairs
all give g. Between two double fibres the four pairs yield just two
syndromes, giving 2 wasted pairs. Thus there are ≥(t−1)+2C(t,2)=t²−1
redundant pairs, so t≤floor(sqrt(E+1)). For N=50, m_g≤14.
The sharper bound for N=47 is m_g≤7.

For nonzero character ξ, with W_A(ξ)=Σ_{a∈A}(−1)^(ξ·a),
Walsh transform of the excess satisfies

    W_A(ξ)^2 = N−2+2 W_e(ξ),
    |W_e(ξ)|≤E, W_e(0)=E,
    Σ_ξ W_A(ξ)^2 =1024 N.

A has an evaluation code with 10-bit message ξ and columns A,
and the excess multiset e gives another evaluation code (repeating
each nonzero syndrome according to excess). Their weights are linked:
if the first code's weight is w, the second is
(2E+N−2−(N−2w)^2)/4 for nonzero ξ.
Adding the all-ones word to the first evaluation code alone gives
a joint (two-block) linear code of dimension11. Its dual split weight
enumerator must have nonnegative integer coefficients; these give
mixed MacWilliams inequalities. When N is odd, translating A by
its XOR sets the XOR to zero, determining the sign of W_A(ξ) from
its absolute value and W_A(ξ)≡N mod4. In that case the unaugmented
joint code has additional odd-degree constraints as well.

Let B4 count four-element zero-sum subsets of A (affine planes).
Each such set admits exactly three pairings, each counted in
C(m_g,2). Consequently

    3B4=Σ_g C(m_g,2)=(E+Σ_g e_g²)/2,
    ceil(E/3)≤B4≤floor(E·floor(sqrt(E+1))/6).

For N=47..50 these constraints combined with the character weight
distribution and all ordinary MacWilliams constraints were tested by
small MILPs. Exact integer-replayed **relaxation** witnesses exist
for every N≥47 (both parity classes at even N).
`spectral-small-lp.py` reproduces them. These are abstract spectra,
not actual point sets. In particular elementary moment tests cannot
alone exclude such N.

A stronger identity uses B6 (six-element zero-sum subsets). Let T_e
sum e_g e_h e_k over unordered triples of distinct nonzero syndromes
with g+h+k=0. Counting triples of A-pairs with their three sums
forming one such line gives

    T_e = C(N,3)+(6N−20)B4+15B6
          − [1023·1022/6 +511E +(E²−Σ e_g²)/2].

The terms arise respectively from edge triangles, stars (4 per
zero-sum four-set) and a length-two path plus disjoint edge
(6(N−4) per zero-sum four-set), and disjoint 3-edge matchings
(15 per zero-sum six-set). On the algebraic side, expand m=1+e
in the line product. Also T_e≥B4: each direction-plane H with
t parallel fully occupied translates gives m_g≥2t for all three
nonzero g in H, hence product of their e at least (2t−1)^3≥t.

`spectral-joint.py` adds all split-weight inequalities for the two
blocks, ruling out some but not all N=47 spectra. An explicit
surviving spectrum for N=47 has absolute Walsh values
(1,3,5,7,9,11) with counts (9,2,373,506,108,25) for nonzero
characters, and B4=29. These pass **every** split MacWilliams
coefficient (including divisibility) for both affine-augmented
and odd-centroid-normalized unaugmented code. There is no
claim that such a spectrum is realizable as a covering A.

Thus an additional structural relation beyond one-character
moments and these coding constraints is needed to exclude N=47.

## Stronger universal lower bound: 47 columns (self-contained)

An additional parity-convolution cut argument supplied by the
independent Dreamer rules out some hyperplane split sizes. Here
is a self-contained completion using only the first two Walsh moments.

Let |A|=47. In a hyperplane split, regard the two opposite
cosets as copies of Q=F2^9 (translate one). Write the two sets
as T,B with odd size b and even size w, b+w=47. Their ordinary
convolution on Q, counting cross pairs, is 1+e with e≥0 and
Σ e=bw−512. Over F2, the indicator of odd-cardinality T
squares to δ_0 under convolution (the off-diagonal terms cancel).
Convolving the relation with T therefore gives

    T*e = B+1     over F2.

The right side has support size 512−w, whereas the left side
has support at most b·Σ e. Hence necessarily

    b(bw−512) ≥512−w.

Cross coverage already forces side sizes 18..29. The displayed
inequality excludes w=18 (29·10<494) and w=28 (19·20<484),
hence every side has size 20..27.

Translate the 47-point set by its XOR σ; since 47 is odd,
the new XOR is zero. Each linear functional therefore takes
value1 on an even number of its points, so nontrivial Walsh sums
are in {7,3,−1,−5}. For every such W,

    W² ≤ 2W+35,

since (W+5)(W−7)≤0. Fourier orthogonality gives
Σ_{t≠0} W_t =1024·1_{0∈A}−47≤977
and Parseval gives Σ_{t≠0} W_t²=1024·47−47²=45919.
The inequality would then give

    45919 ≤2·977+35·1023=37759,

impossible. Thus no 47-point difference basis exists, and
**l_2(10,2)≥47**.

No external code-nonexistence result is needed. Independently,
the same split-size exclusion leads to a [46,10,≥20] linear
evaluation code after translating a point to zero and deleting it.
The published upper distance is19 (https://www.codetables.de/BKLC/BKLC.php?q=2&n=46&k=10),
following via residual/shortening arguments from Ytrehus–Helleseth,
"There is no binary [25,8,10] code", IEEE Transactions on Information
Theory 36 (May 1990), 695–696, DOI 10.1109/18.54894.
The Walsh proof above bypasses all of this.

## Stronger maximum pair-multiplicity for N=47,48,49,50

Let t=m_g. In the quotient Q=F2^9 by the direction g,
let D be the t double fibres and S the s=N−2t singleton fibres.
For a nonzero quotient difference q define P(q) as twice the
number of unordered D-D and D-S fibre pairs giving q, plus the
number of unordered S-S fibre pairs giving q. This is an upper
count of how many distinct lifts can be represented (D-D gives
2, not 4). It is necessarily ≥2 for every q≠0, since both lifts
must be covered. Its total is 2C(t,2)+2ts+C(s,2)=C(N,2)−t².
So R(q)=P(q)−2 for q≠0, R(0)=0, is nonnegative integral with

    L=Σ R=E+1−t².

For a nonzero character χ, put X=Σ_Dχ, Y=Σ_Sχ. Transforming P
gives X²+2XY+Y²/2−N/2, and transforming 2+R gives
−2+L−2j, where j is the weight of the character evaluation
on the multiset of quotient points repeated R(q) times.
Thus

    (2X+Y)²−2X²=N−4+2L−4j,                 (norm equation)

with |X|≤t, X≡t mod2, |Y|≤s, Y≡s mod2.
This small arithmetic filter has the following consequences.

### N=50, t=14: impossible

Here L=7, so there is a nonzero character annihilating the support
of R (rank≤7<9), giving j=0. The norm equation becomes
(2X+Y)²−2X²=60. Both X,Y even, so dividing by4 yields
z²−2x²=15. Modulo3, x,z must both vanish, contradicting modulo9.
Hence m_g≤13 for every 50-point difference basis.

### N=49, t=12: impossible

Here L=10. The finite norm filter (|X|≤12 even, |Y|≤25 odd)
gives j∈{4,6,10}. In particular no nonzero character can
annihilate R's support, so its evaluation code has length10,
dimension9, minimum distance≥4, violating Singleton.
Thus m_g≤11.

### N=48, t=10: impossible

Here L=6, and the norm filter gives j∈{0,5,6}. If the R-code
has two independent nonzero words, those two and their sum
have total weight at least15, but each coordinate contributes
at most2 to that total, contradiction. Thus rank1. Since all
R columns nonzero, all six are copies of one q, so nonannihilating
characters give j=6. At j=6 the norm equation forces |X|=4:
divide by4, z²−2x²=8 with |x|≤5, whose only |x| is2.
The 256 characters not annihilating q therefore contribute
256·16 to the squared Walsh norm of D. Yet the sum over those
characters is

    256·(|D|−|D∩(D+q)|) ≤256·10,

by character orthogonality. Contradiction. Hence m_g≤9.

### N=47, t=7: impossible (independent of the nonexistence above)

Here L=10; the filter gives j∈{0,4,8,10}, so R-code rank k
is at most6 by Griesmer bound with minimum distance4.
The annihilator of R's support has size 2^(9−k).
For every nonzero character there, j=0 forces |X|=3:
check odd |X|≤7 in (2X+Y)²−2X²=63.
For the zero character, X=7. Parseval on this annihilator says
its cardinality divides 49−9=40 (sum X² is a multiple of its
size by grouping D points into dual cosets). Thus k≥6, hence k=6.
But a length10, dimension6 code of distance≥4 has a 4-row
parity check with ten distinct nonzero columns and no dependent
triple. A sum-free subset of F2^4 has size at most8, since
its translate by any one member is disjoint. Contradiction.
So m_g≤6 for N=47.

The listed finite norm filters can be replayed with
`quotient-norm-filters.py` below; no search over point sets.

## Rigidity of a 16/33 hyperplane cut for N=49

This does not exclude every 49-point basis, or even every one with
such a split. It reduces the most asymmetric allowed cut to an
exact tiling or signed tiling.

Assume A has 49 points and a split into sizes16/33. Translate by its
XOR so the new XOR is zero (odd cardinality). Let B16 be the
even side and T33 the odd side, as subsets of Q=F2^9 after
translation of the even coset to Q. Every nonzero linear functional
on A takes value1 on even size, so B is the side opposite zero.

Cross convolution T*B=1+e with e nonnegative integral of total
33·16−512=16. Modulo2, odd |T| gives T*e=B+1. If any e(q)≥2,
the support of its reduction mod2 has size at most14, so T*e mod2
has support ≤33·14=462, whereas B+1 has size496. Thus e is
the indicator of a set E of size16. The real convolution T*E is
odd on B^c and even on B, hence T*E=1_{B^c}+2R for nonnegative
integral R of total (528−496)/2=16.

For a nonzero character, writing hats for Fourier sums,

    T̂ B̂=Ê,   T̂ Ê=−B̂+2R̂,
    (T̂²+1) B̂ = 2R̂,    |R̂|≤16.

If σ_B=XOR(B)≠0, exactly256 characters have B̂≡2 mod4,
and hence B̂≠0 and |T̂|≤3 (T̂ odd). On this character half-space,
orthogonality gives

    Σ T̂² =256(33−2m_T(σ_B)).

Each unordered T-pair is an A-pair, so m_T≤11 by the uniform
multiplicity bound above. Thus the sum is ≥256·11, incompatible
with ≤256·9. Therefore σ_B=0, forcing B̂ divisible4 and
σ_T=0 (the total XOR of A is zero, and translation of an even side
does not affect XOR). At every nontrivial character with B̂≠0,
the displayed inequality forces |T̂|=1. Since T̂≡33=1 mod4
we have T̂=+1, so Ê=B̂. This also holds when B̂=0 and at zero
(the cardinalities match). Fourier inversion yields E=B. Therefore

    T*B=1+B, or (T−δ_0)*B=1.

If 0∈T, deleting it gives an actual tiling of Q by a 32-point
set and B16. Otherwise this is a signed tiling, with an isolated
negative coefficient at zero in its 32-total-mass factor.

There is additional geometric rigidity. For each nonzero h
with m_T(h),m_B(h)>0, pairing a T h-pair with a B h-pair yields
two distinct duplicate cross sums q,q+h. These must both lie in B.
Since every duplicate has exactly two representations, the resulting
B h-pairs are distinct across input pair choices; hence
m_T(h)m_B(h)≤m_B(h), forcing m_T(h)=1.

If 0∉T, put an edge on B whenever its endpoints differ by a
member of T. Every vertex has degree2, because T*B(q)=2 on B.
For a vertex q with neighbors q+t1,q+t2, the fourth point
q+t1+t2 is another duplicate cross sum, hence lies in B.
Degree2 forces these four vertices to form a component.
Consequently B partitions into exactly four affine planes, each
generated by two labels in T. If 0∈T, deleting the loop from
the analogous graph leaves a perfect matching, consistent with
the genuine tiling above.

## Prior method attribution (Struik)

R. Struik, *Covering Codes*, PhD thesis, Eindhoven University of
Technology (1994), Chapter 3, Lemma 3.11 and Lemma 3.16,
https://pure.tue.nl/ws/files/2274131/425174.pdf#page=54 .
These are direct prior art for hyperplane weight and two-level
intersection restrictions on linear codes of dual covering radius two,
including the crossing bound w(n+1−w)≥2^(m−1), and translating
to reverse a cut via Corollary 3.9. Section 3.3.1 also explicitly
uses parity restrictions on weights to strengthen the sphere bound
for several other codimensions; codimension10 is not included in
the listed bound 3.15. The above parity-convolution argument and its
odd-centroid first/second moment finish are presented as an explicit
proof for codimension10, not a claim to have invented hyperplane
or parity methods.

### Entirely combinatorial final contradiction for the 47-point case

The parity convolution argument above leaves w in {20,22,24,26}. On this interval, (w−20)(26−w)≥0, equivalently w(47−w)≥520+w. Every nonzero point lies on the 1-side of exactly 512 nonzero functionals, and at most one point of A is zero. Thus the sum of w over the 1023 nonzero functionals is at least 512·46=23552.

Each unordered pair of distinct points is separated by exactly 512 functionals, so the sum of w(47−w) equals 512·C(47,2)=553472. The inequality instead forces it to be at least 520·1023+23552=555512, contradiction. This avoids any Fourier or Parseval result in the proof of the improved universal lower bound. Convolution mod 2 itself is just cancellation of distinct ordered pairs.

## Conditional A49 multiplicity bound m≤9 if |W|≤11

This assumes a hypothetical 49-point difference basis without any
cuts of sizes16,17,18 (so all nontrivial Walsh amplitudes≤11).
The unconditional bound m_g≤11 holds above. Use the quotient norm
equation from that section, with D double fibres, t=m_g.

For t=11, L=33. The norm
W²−2X²=111−4j, 0≤j≤33, forces nontrivial |X|=11
only if |W|≥15, and |X|=9 only if |W|≥13.
Indeed the minimum W² for those X is 221 and141, respectively.
Thus neither |X|11 nor |X|9 occurs. The former means D11 has
full affine rank9. Eleven points of full affine rank9 have exactly
one nonzero affine dependence (among augmented vectors), on an
even-size support of at most10. A point outside that dependence
is outside the affine span of all others, so an affine functional
separates it from the others, forcing abs Walsh9. Contradiction.

For t=10, L=54. Norm W²−2X²=153−4j implies |X|10
forces W²≥137>121, impossible. So D10 of full affine rank9
is an affine basis of its quotient F2^9. For a nonzero character
whose smaller side on D has size k:
- k=1: |X|8. W²=281−4j≤121 forces j≥40.
- k=2: |X|6. W²=225−4j≤121 forces j≥26.

The classes have 10 and45 characters, so the sums of their
R-code weights are respectively at least400 and1170.
Every nonzero quotient vector is uniquely the sum of an even
subset of D's affine-basis points, of size ℓ∈{2,4,6,8,10}.
It evaluates1 on exactly ℓ characters of k=1 class, and
ℓ(10−ℓ) of k=2 class (choose a 2-subset with odd intersection).
Since 4ℓ+ℓ(10−ℓ)≤48 for those five ℓ values, count each
direction with its R multiplicity to obtain

    4·400+1170 ≤48·54,

which is false (2770>2592). Therefore m_g≤9 under this
conditional Walsh cap. Pure finite norm arithmetic; no solver
or point-set search required.

## Conditional A49 multiplicity strengthened further to m≤5

Continue to assume |W|≤11 for all nontrivial ambient characters.
Use the same quotient by g, D double fibres (size t), S singleton
fibres (size49−2t), R capacity excess L=154−t².
For a nonzero character annihilating the direction space of D,
|X|=t, so the norm equation simplifies independently of t:

    W²=353−4j.

Allowed j≥58, next 68 (corresponding magnitudes 11 and9),
and any further j is at least76. In particular, if the annihilator
has dimension k, its average nonzero evaluation weight is at most
2^(k−1)L/(2^k−1), because each R-point outside the D direction
space contributes exactly 2^(k−1) to the sum of these weights.

### t=9, L=73

D9 has affine rank≤8. If rank≤7, annihilator dim≥2 gives
average≤(2/3)73<58. Thus D is affine basis of an 8-dimensional
hyperplane H in the nine-dimensional quotient. Its unique nonzero
annihilator has weight R_out≥58.

There are nine nonzero restrictions to H separating one affine-basis
point, each with two extensions to quotient chars. They have |X|7.
The norm table gives possible weights j={42,52,60,66,70,72};
the next after42 is52. For any such restriction, its two extensions'
weights sum R_out+2 R_in_i≤146−R_out≤88. Thus both weights42,
sum84. R_out cannot68 (that would bound sum≤78), hence R_out=58
and R_in_i=13 for all nine restrictions. Summing gives117.
However any R point in H is a sum of an even subset of D's affine
basis and thus is detected by an even number of these restrictions.
Weighted sum must be even, contradiction.

### t=8, L=90

D8 rank≤7; if rank≤6 then annihilator dim≥3 avg≤(4/7)90<58,
impossible. Thus D is affine basis of a 7-space H. Three nonzero
annihilator weights sum 2 R_out≤180; as each≥58 and next≥68,
all must equal58. Thus exactly29 R-mass in each of the three
outside H cosets (invert the three two-term sums).

Let s_0,s_1,s_2,s_3 be singleton fibre counts in the four H cosets,
total33. For each nonzero H-quotient shift i, summed pair capacity
P equals 2·128+29=285. The double fibres all lie in H, so

    (16+s0)s_i+s_j s_k=285   for {i,j,k}={1,2,3}.

Subtract two equations. Either all three external counts equal s
or some unequal pair forces the third equal16+s0.
If all equal, s0=33−3s gives 49s−2s²=285, with roots9.5,15
(the latter impossible s0<0). If unequal, say s3=16+s0 then
s1+s2=17−2s0, giving285=(16+s0)(17−2s0)≤272 for s0≥0.
Contradiction.

### t=7, L=105

D7 rank≤6; if rank≤5, annihilator dim≥4 avg≤(8/15)105=56<58.
Thus rank6, annihilator dim3. Seven nonzero weight values sum
4 R_out≤420, min406, next increments≥10. The sum must be divisible4,
so exactly one weight68 and six58. (Any next weight≥76 would exceed420.)
Hence their full A Walsh magnitudes are six11 and one9.
Translate D into H=its affine direction space. On the quotient by H,
let w0 be the full A occupancy in the zero cell (double fibres count
two each), so w0≥14. Fourier inversion at0 gives

    w0 = (49 + sum of six signed11 and one signed9)/8.

Maximum numerator124; changing any sign subtracts at least18, leaving
≤106<112. Thus all positive, but 124/8 not integral. Contradiction.

### t=6, L=118

D6 rank≤5, annihilator dim d≥4. Translate D into its span direction
H in the nine-dimensional quotient; project full A occupancies
(including two per double fibre) to the quotient by H. Denote by w0
its zero-cell occupancy, at least12, and by s its projected XOR
centroid. Every nontriv Walsh magnitude≤11; since total49 odd, signed
W≡1−2χ_lin(s) mod4. If s=0, max positive W is9 and
w0≤9+40/2^d≤11.5, impossible. If s≠0, half the chars have
positive max11, half max9, so w0≤10+40/2^d. This implies d=4
(rank5), w0=12. Hence no singleton lies in H.

The maximal signed Fourier values on nonzero chars are11 when
χ(s)=−1 and9 when χ(s)=+1. Their sum plus49 is200; since
16 w0=192, total deficit from these maxima is exactly8, each
deficit a multiple4. The baseline spectrum (10−χ(s) at every
frequency except zero, zero value replaced by49) inverts to

    w_base(v)=10δ_0(v)−δ_s(v)+2.5.

Actual occupancies are obtained by subtracting
(1/16) times the sum of deficit coefficients times chars at v.
That sum is bounded by8 in absolute value. To obtain an integer
from a half-integer baseline it must equal ±8 for every v.
If two distinct chars carry positive deficit, choose v where
their signs differ; would give a smaller absolute sum, impossible.
Hence exactly one nontriv char τ has deficit8. Thus

    w(v)=10δ_0(v)−δ_s(v)+2.5−0.5χ_τ(v).

We must have χ_τ(s)=−1. Indeed baseline squared Fourier values
are101−20χ(s), except zero where replace81 by2401. If τ(s)=+1,
its W is reduced9→1 so squared reduction80. Inverse squared
spectrum at s gives w*w(s)=145−20−5=120. The unordered full-A
pair count for that quotient shift would be60, below required64
(the fiber of this quotient on ambient F2^10 has size64).
Hence χ_τ(s)=−1. The 15 outside H-coset singleton populations
are consequently eight size2 (including s), seven size3.
For all nonzero q inside H, total upper pair capacity P(q)
must be ≥2 per q, hence ≥2(32−1)=62. But all double fibres
lie in H, no singleton in H, so total P over nonzero H shifts is

    2C(6,2) +8C(2,2)+7C(3,2)=30+8+21=59,

contradiction.

Therefore t=6,7,8,9,10,11 all impossible under the stated cap,
so **m_g≤5 for every g** and excess per syndrome≤4.
These arguments are exact and use no enumeration of point sets.

### If A49 has |W|≤13 then all pair multiplicities are at most10

The unconditional norm bound gives t≤11. Suppose t=11, so L=33. Restricting the norm equation by |W|≤13 gives the following exact allowed character weights j of R for |X|:

    1: 8,16,22,26,28
    3: 2,12,20,26,30,32
    5: 10,20,28
    7: 10,22,32
    9: 26
    11: none

These are obtained simply by substituting odd |W| from1 through13 into
j=(N−4+2L+2X²−W²)/4 and keeping integers in [0,L] (Y bound may only restrict further).

Since no nonzero character can have |X|11, D11 has full affine rank9. Its unique affine dependence has even cardinality ≤10; at least one point is outside the affine span of the other ten. Choose a character λ separating that point from the rest, so |X|9 and jλ=26. Thus R mass on ker λ is only 7. There is a character χ distinct from0 and λ annihilating the support of this inside mass (dimension of annihilator at least2). Consequently jχ+jχ+λ=26. Since λ separates just one D point, |Xχ| and |Xχ+λ| differ by2 or both equal1, unless one is11 (already impossible). But no two allowed entries from neighboring rows in the table, including the pair of rows (1,1), sum to26. Contradiction. This proves the stated conditional cap10 without any search over sets.

### Strengthening the conditional cap11 bound to m_g≤4

Suppose t=5 and |W|≤11. In the nine-dimensional quotient by g, translate the five double-fibre points D into their affine direction H, and let d=9−dim H≥5. Write w for the occupancy distribution of all49 original points on the quotient by H, w(0)≥10, and s for its XOR centroid. For s=0, the positive Walsh bound is9; w(0)≤9+40/2^d, so only d=5,w(0)=10 is possible. Relative to the baseline with all nontrivial Fourier coefficients9, total deficit is8, and nonzero cells have baseline occupancy 40/32=1.25. Integrality requires the Fourier sum of deficits to equal +8 at every nonzero cell, impossible since positive deficits occur only at nontrivial characters.

If s≠0, positive Fourier bounds are 10−χ(s) on nonzero characters χ. Thus w(0)≤10+40/2^d. The case d=5,w(0)=11 again has deficit8 and baseline1.25 on generic cells; integrality demands +8 at every cell apart from 0,s, impossible since every nontrivial character is negative somewhere outside those two cells. In all other cases w(0)=10. Baseline inverse is 10δ_0−δ_s+40/2^d, and total Fourier deficit40. If d≥7, every generic nonzero cell has occupancy at most80/2^d<1, a contradiction. If d=6, write deficit=4g with g a nonnegative integer distribution of total10 on nontrivial characters. Generic occupancies are 0 or1 and w(s)=0; hence ĝ(v)=10−16w(v) for generic v, and ĝ(s)=−6. Thus ĝ is either10 or−6 everywhere, with exactly24 values +10 (39 singleton cells and s are negative). But the +10 locus is the annihilator of the support of g and has power-of-two size. Contradiction.

It remains d=5,w(0)=10. The same deficits 4g of mass10 give ĝ∈{10,2,−6}. Define u=(10−ĝ)/8∈{0,1,2}, so w=10δ_0−δ_s+u. Repeating each character according to g gives a binary doubly-even length10 evaluation code of dimension k, because u is half its weight in units of2; equivalently code weights 4u. It is self-orthogonal and cannot have dimension5: a self-dual even code would contain all-ones of weight10, not divisible by4. Hence k≤4. Let G=2^(5−k) be its annihilator size. Then u is invariant by translations in the annihilator K, u(0)=0, sum u=40, and #u2=8+G. Nonnegative w(s) requires s outside K and u(s)≥1. For any nonzero q in K, w*w(q)=56+2G−2u(s)≥64 by difference coverage, so G−u(s)≥4. Thus k≤2; k≥2 from sum u=40. For k=2 the evaluation code has one weight4 and two weight8 words, giving u values0,1,2,2 on the four K cosets. If s is in a u2 coset, convolution at s is 32+40−20=52<64. Thus s is in a u1 coset, and w(s)=0. There are seven singleton layers, sixteen double layers, and no further occupancy in the H layer.

Now D is an affine basis of H=F2^4, normalized {0,1,2,4,8}. Its five missing nonzero directions are C={7,11,13,14,15}. For a shift d in either u2 coset, obligatory cross pairs comprise20 from D and the double layer S_d, and14 from the seven singleton layers paired with opposite double layers, giving only2 slack above32. If the two points in S_d have projected difference in D+D, the two D translates overlap in two locations, wasting4 full lifts, impossible. Thus their difference j_d belongs to C. The complementary hole H minus D union (D+j_d) has six points; direct inspection of the five j shows its only edges in directions C are the three matched edges in direction j_d. Hence any opposite double layer of difference not j_d covers at most one of the remaining12 required full lifts. At most two of seven can fail to match, so at least five of the seven opposite double layers have direction j_d. Two distinct j_d within the same coset would force ten matching layers among only eight; all directions in each coset are consequently equal, and the two cosets have the same direction. But the internal kernel directions missing from D are the five C directions, and the sixteen double layers must cover both lifts of each of them. A single direction cannot do this. Contradiction.

Thus cap11 implies m_g≤4. All steps are finite arithmetic or exact structural inequalities, with only the five elementary six-point hole checks.
