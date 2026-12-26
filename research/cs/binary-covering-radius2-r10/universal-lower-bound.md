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
