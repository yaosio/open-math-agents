# Tagged four-tile theorem and support-nine profiles 13/14

Ordinary mathematical reduction with earlier exact finite certificates;
not Lean. Applies to support-nine second canonical shape
{0,1,2,3,4,5,6,8,9} with six size-four fibers at0..5 and size-eight
fiber at6; exterior fibers 8 and9 have total18. This includes root's
profiles 13 and14 (ordered labels 6,8,9,0,...,5).

## 1. Tagged kernel

Let D=F₂⁶. Combine quotient bit0 into K=D×F₂(tag), a seven-dimensional
kernel; remaining quotient has three bits. Let
X_i=(A_{2i}×{0}) ∪ (A_{2i+1}×{1}) for i=0,1,2, and X_3=G×{0},
where G=A_6. All four X_i have size8. Their quotient labels are
0,1,2,3 (an affine 2-space).
Let Y=(E×{0})∪(F×{1}) be the size18 exterior fiber at new quotient
label4.

The six original q2..7 shifts have capacity exactly 64, so for each
nonzero quotient difference in {0,1,2,3}, the two opposite-pair
sums of X_i are each injective, size64, and disjointly partition K.
In particular, all six pairs of X_i have injective sums (D(X_i) are
pairwise disjoint), and there are no quadruple choices
x0+x1+x2+x3=0.

## 2. Fourier classification of tagged XOR labels

For each character χ of K, let f_i(χ)=sum_{x∈X_i}χ(x).
At every nontrivial χ, the three partition identities are

    f0 f1 + f2 f3 = 0
    f0 f2 + f1 f3 = 0
    f0 f3 + f1 f2 = 0.

A real solution has at most one nonzero entry, or all four nonzero
with equal absolute magnitude and negative product. (If two nonzero,
their pair forces the opposite pair nonzero; divide the equations.)

Let t_i=XOR(X_i). Since |X_i|=8, f_i/2 parity equals the binary
character value on t_i. Thus every functional on K gives a binary
word of length4 in the linear image c↦(c(t_i)) with weight0,1,4.
Such a linear code is trivial, spanned by one singleton indicator,
or spanned by the all-ones word: two singletons sum to weight2,
and singleton plus all-ones gives weight3.
Therefore t_i all zero, exactly one nonzero, or all equal nonzero.

If exactly one t_i=t≠0, every character χ(t)=-1 has only that
entry odd (f_i/2), hence only that Fourier entry nonzero. Each of
the other three indicators is therefore invariant under t by
Fourier inversion. This contradicts their pairwise injective sums,
since t is a common nonzero internal difference.

In the remaining nonzero case all t_i=t∈D (all tags XOR to zero).
For any χ of D with χ(t)=-1, consider its two extensions to K by
the tag character. Write a_i=hat(A_{2i})(χ), b_i=hat(A_{2i+1})(χ),
and g=hat(G)(χ); the tagged Fourier values are a_i±b_i and g.
All divided by two are odd and nonzero; hence both |a_i+b_i|
and |a_i-b_i| equal |g|. Subtract squared magnitudes to obtain
a_i b_i=0. The nonzero one of a_i,b_i is therefore ±2:
it is 2 times odd and each half fiber has size4. Thus |g|=2
and |a_i|²+|b_i|²=4 at all 32 characters with χ(t)=-1.

Parseval/character inversion of the autocorrelation yields

    |G ∩ (G+t)| = (64*8 - 2*32*4)/64 = 4,
    |A_{2i} ∩ (A_{2i}+t)| + |A_{2i+1} ∩ (A_{2i+1}+t)|
                 = (64*(4+4) - 2*32*4)/64 = 4.

So t is both a nonzero internal difference of G and of at least one
small four-fiber. This contradicts injectivity of the pair sum with
G (as tagged sets). Thus all four t_i=0.

The all-zero conclusion uses the tag balance/size-four-half and
G-in-tag0 features, not merely an abstract four-set system.

## 3. Four XOR-zero tagged tiles must all be affine linear

All Fourier coefficients are multiples of4, values0,±4,±8.
For a set X_i with affine span direction W_i of dimension r_i,
the magnitude-eight support is W_i^⊥, of size m_i=2^(7-r_i).
Parseval gives total nonzero support size 64−3m_i:
magnitude-four entries count (128*8−64m_i)/16=64−4m_i.

At a nontrivial character, any two nonzero entries imply all four
nonzero with equal magnitude. Hence pairwise support intersections
all equal the common support I (including trivial). Common magnitude
eight entries count g=2^(7-dim W) where W=sum W_i, and the remaining
common magnitude-four entries count h.

No quadruple sum zero gives, by Fourier inversion at zero,

    0 = Σ_χ f0(χ)f1(χ)f2(χ)f3(χ)
      = 4096 − 4096*(g−1) − 256*h.

Here the trivial char product is positive 4096, all other common
products negative. Thus h=16(2−g): either W dim6, g=2,h=0 or
W dim7, g=1,h=16.

If any X_i is affine-linear, translate it to a linear 3-space U
and project other three into K/U (16 points). Their projections
each have size8 because their sums with U are injective. Opposite
pair sum partition forces the sum of two projected sets to lie in
eight quotient cosets (complement of the translate covered by U
and the third set). Two size-eight sets whose sum has size≤8 must
both be cosets of the same 3-dimensional subspace H: all translates
of one by points of the other must coincide, and the stabilizer's
size then is at least8 and at most8. The third projected set is the
complementary H-coset. Hence the four sets lie in affine cosets of
the common 6-space preimage of H. Independently translate them
into that space, preserving pair-sum injectivity. All six sums then
fill that 64-point space. The four-tile theorem in
agent-sixfibers-obstruction.md forces all four affine 3-spaces.

It remains to exclude the possibility all four nonlinear. For these,
r_i≥4 hence m_i≤8. Since pairwise support intersections all equal I,
union support size is Σ(64−3m_i)−3(g+h)≤128. If W dim6
(g=2,h=0), this implies Σm_i≥41, contradicting ≤32. If W dim7
(g=1,h=16), it implies Σm_i≥26. At least three r_i must then be
exactly4 (two rank4 and two higher give at most8+8+4+4=24).

Every rank4 XOR-zero eight-set is periodic tetrahedron, with a
unique nonzero period p_i (see seven-support proof). Its Fourier
magnitude-four support is an affine 5-space not containing zero:
quotient by p_i, within its 3-dimensional projected span the
tetrahedron's odd Fourier characters (i.e. coefficient magnitude2)
form the affine hyperplane χ(tetrahedron XOR)=−1; lift back
including vanishing on p_i and all ambient extending chars.

Two of the three rank4 magnitude-four supports intersect in
exactly the shared h=16 chars, an affine4-space P not containing0.
Its linear span is dimension5. Each rank4 period p_i annihilates
every character in P, because nonzero Fourier coefficients of
an indicator invariant by p_i must satisfy χ(p_i)=1.
Thus three periods lie in the 2-plane L=(span P)^⊥. They are
distinct by pairwise sum injectivity, exhausting the three
nonzero vectors in L.

The fourth eight-set has no internal difference in L\{0};
otherwise it would share that period-difference with one of the
three others. Hence its projection to K/L (32 points) is injective,
giving an eight-set with unchanged Fourier coefficients for all
characters in L^⊥. But P⊂L^⊥ consists of 16 characters at which
that indicator has Fourier magnitude4. The sum of their squared
magnitudes is 16*16=256, equal to the entire Parseval budget
32*8=256, leaving no room for the trivial coefficient 8².
Contradiction.

All four tagged tiles are therefore affine 3-spaces.

## 4. Reduce the exterior fiber to the solved six-fiber case

Write W for the common six-dimensional direction space of the four
tagged tiles; all four directions are pairwise complementary
3-spaces in W, because each pair sum is injective. In section3 the
linear case established that all project to cosets of one W.
(Equivalently, any two pair-sum directions each span6; distinct
affine 6-hyperplanes in K cannot be disjoint, hence all pair-sum
directions coincide and contain all four directions.)

The exterior fiber Y at quotient label4 must sum with EACH tagged
X_i to cover all K, since each quotient shift 4+i is unique.
Split Y by the two cosets of W, translating each layer to W:
Y=Z0 ∪ (Z1+t). Every Z_j must meet all eight cosets in W of each
of the four complementary 3-subspaces. In particular |Z_j|≥8;
since |Y|=18 the sizes are 8+10 or9+9.

Zero quotient shifts in K are covered solely by internal differences
of the five exterior/old tagged fibers (X_0,X_1,X_2,X_3,Y).
The four old internal difference sets lie entirely in W and cover
exactly28 nonzero W vectors (seven each, disjoint).
Therefore the exterior Y must cover all 64 shifts in the other W
coset by Z0+Z1, and their within-layer differences must cover the
35 missing nonzero W vectors.

This is precisely the four-linear six-fiber case already excluded
in agent-sixfibers-obstruction.md:
after normalization, 84 nine-sets and 3570 pair possibilities, or
12 eight-sets and 2134 ten-sets and 25608 pair possibilities;
no within-layer difference union covers the missing35.

Thus both support-nine profiles13/14 are impossible, regardless
of the actual 8/10 or9/9 split of the exterior half-fibers.

The optional 128-variable G-linear SAT models
agent_support9_glinear.py also produced UNSAT for 8+10 (~171s),
while 9+9 was stopped; the general reduction above supersedes
both SAT runs and uses the prior small exact certificates.

## 5. Stronger universal XOR step and support-ten extension

The tag balance argument in section2 can be replaced by a stronger
argument valid for ANY four size-eight sets in F₂⁷ whose opposite pair
sums partition exactly as above. The only unresolved parity case there
was t_i all equal nonzero t. On the 64 characters with χ(t)=-1,
all four Fourier coefficients are nonzero of the same odd-half
magnitude, either2 or6. Let k be the number of these characters at
which the common magnitude is6. On even characters the common
nontrivial magnitudes are4 or8; let h count shared magnitude4 and g
count shared magnitude8 including trivial. No quadruple sum zero
then yields

    4096 = 64*16 + k*(1296-16) + 256*h + 4096*(g-1),
    16 = 4 + 5k + h + 16*(g-1).

Thus g=1 and 0≤k≤2. For each of the four sets, the total Fourier
energy on odd characters equals 64*4 + k*(36−4) =256+32k.
Its autocorrelation at t is therefore

    (128*8−2*(256+32k))/128 = 4−k/2.

For nonzero t, this intersection size must be an even integer
(translation by t pairs the elements of the intersection).
Among k=0,1,2 only k=0 is possible. But then t is a common nonzero
internal difference of all four sets (each intersection size4),
contradicting injectivity of their pair sums.

Consequently the all-zero XOR conclusion, and the all-affine
classification of section3, hold with no tag balance hypothesis.

Apply to canonical support-ten first shape
{0,1,2,3,4,5,6,7,8,9}. When each pair (0,1), (2,3), (4,5),
(6,7) has total population8, and the exterior pair (8,9) total18,
combine the low quotient bit into the seven-dimensional tagged
kernel. Four interior tagged fibers are size8; their quotient
labels form a 2-space. For any of its three nonzero differences,
pair capacity equals2*8*8=128; all shifts must be covered, so the
opposite pair sums are exactly the tiling of section1. The universal
XOR-zero and four-affine theorem applies. The exterior fiber of
size18 is excluded by the very same W-layer obstruction of
section4, regardless of the half split.

Of the 218 canonical size profiles in profilecases/10-0.txt.profiles,
29 are thereby excluded. Zero-based line indices:
0,1,25,26,48,49,50,90,91,92,122,123,124,125,126,152,153,154,155,156,
177,178,179,180,181,182,183,184,185.
