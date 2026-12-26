# Obstructions for two structured 50-point difference bases

The radius-2 target is a 49-element nonzero set S of F2^10 with
{0} ∪ S ∪ (S+S) = F2^10. Equivalently A=S∪{0} is a 50-point
difference basis (every nonzero syndrome is a sum of two distinct points).
Affine translation preserves the latter property, so 0 can be chosen
after a construction. These are obstructions to **restricted architectures**,
not a lower bound for unrestricted 49-column sets.

Primary known construction: Stephen Wu, arXiv:2608.27494 (2026),
https://arxiv.org/html/2608.27494v1 . A 50-column code was found from the
Kaikkonen–Rosendahl 51-column code, and an attempted 49-column search
stopped with seven missing syndromes. Exact target and positive-only
submission checker: https://lefttosolve.com/cs/p/binary-covering-radius2-r10 .

## 1. Cubic APN graph in F32 × F32

Set G={(x,x³):x∈F32}. For each nonzero a, the graph pair outputs
with first coordinate a have second coordinate
a³(1+t+t²), t∈F32. These are 16 distinct values, exactly those
y with Tr(y/a³)=1: the trace-zero image of t²+t has 16 elements,
and Tr(1)=1. Thus G+G has 497 elements including zero, and misses 527.

An extra point (u,u³+d), d≠0, hits exactly 17 holes via its sums
with G: one vertical syndrome (0,d), and one hole for each a≠0
with Tr(d/a³)=1. Cubing permutes the 31 nonzero field elements.
Hence a difference basis containing 31 points of G is impossible:
its extension by the missing point of G has ≤19 extras and covers
at most 19·17 + C(19,2)=494 holes.

For a basis with ≥30 points of G, extend it to contain G and write
its at most 20 extras as (u_i,u_i³+d_i). There must be exactly 20,
since 19 cannot suffice. Let q_a count unordered extra pairs with
first-coordinate difference a, and k_a=count of i with
Tr(d_i/a³)=1. Then necessarily

    q_0 ≥ 11, q_a ≥ 16−k_a (a≠0).

These lower bounds sum to 187, versus 190 available extra pairs.
Only three representations may be wasted, and at most three extra
pairs can have sums already in G+G. In particular this is an exact
small-slack packing problem, not a generic 50-point search. It
does not prove impossibility of 30 fixed points.

## 2. Full vertical 4D subspace + graph on opposite coset

Use F2^10 = F2^4 × F2^5 × F2. Take the vertical subspace
H=F2^4 × {0} × {0}, all 16 points, and all 32 graph points

    G={(f(x),x,1): x∈F2^5}, f:F2^5→F2^4.

H+G covers the entire last-bit-1 coset. We seek two extra points
to complete the last-bit-0 coset. For a≠0 let m_a(y) be the number
of unordered pairs {x,x+a} with f(x)+f(x+a)=y. Then sum_y m_a(y)=16.
Each y with m_a(y)=0 needs a supplemental representation by an extra
point.

Let d=⊕_x f(x). For every a≠0,

    ⊕_{m_a(y) odd} y = d

because each x is used once in the 16 unordered pairs.
For b∈F2^4 define scalar autocorrelation

    C_b(a)=Σ_x (-1)^(b·(f(x)+f(x+a)))
          =2 Σ_y m_a(y)(−1)^(b·y).

For b≠0, a balanced m (all ones) means C_b=0. With h missing
outputs, |C_b| ≤4h. Moreover C_b(a)≡−4(b·d) mod8
because number of unordered pairs with b·(f(x)+f(x+a))=1
has parity b·d.

### Both extras inside the last-bit-0 coset: impossible

Let their F2^5 projections be a1,a2. In the inner coset, the only
additional coverage outside H+H is via H+each extra (at a1 or a2)
or the one extra-extra pair (at a1+a2). At every other shift,
m must be balanced; hence d=0. At the extra-extra shift alone
(if distinct from a1,a2), at most one output may be missing,
but then C_b(a) is both divisible8 and bounded4, hence zero.
Thus all nonzero scalar components have autocorrelation supported
only at a1,a2. Omit any zero or duplicate shifts.

For an arbitrary nonzero b, let Walsh_b(t)=Σ_x(−1)^(b·f(x)+t·x).
Then Walsh_b(t)² is Fourier transform of C_b, with C_b(0)=32.
If support comprises two different nonzero shifts a1,a2, they
are linearly independent, and one can flip both signs simultaneously.
Opposite sign choices yield two even-integer squares summing 64.
Only 0 and 64 can do so. Hence each Walsh square is 0 or64,
and all four sign choices force exactly one nonzero autocorrelation
coefficient at a1 or a2, equal ±32 (the conclusion also holds if
only one supported shift is available; no shifts is impossible).
A coefficient ±32 means the corresponding derivative of scalar
b·f is constant.

For a fixed a, the b for which the derivative is constant form
a linear subspace. Two proper subspaces cannot cover F2^4, so
all scalar components have constant derivative in one common
nonzero direction a. Subtract a linear map so f is constant on
cosets of a. The resulting function of four input bits has
every nonzero scalar component bent: its nonzero autocorrelations
vanish, as follows by lifting shifts to F2^5. This is impossible:
for b≠0 the Walsh sum at zero must be ±4, and each output fiber
cardinality, by inverse Fourier, would be (16+4 times a sum
of 15 signs)/16, not an integer. (Same argument works for
any output dimension ≥3.)

### Exactly one extra inside: impossible

Let a1 be its nonzero F2^5 projection, if any. For any a≠a1
the only available additional pair in the inner coset is the
outside extra with one graph point, so there is at most one
missing output. All b∈d⊥ have C_b(a)=0 by divisibility and bound.
This is a subspace of dimension at least3. Each such nonzero
scalar component has autocorrelation supported only at a1;
the same Walsh argument forces constant derivative in direction
a1. If a1=0 the Walsh argument already gives contradiction.
Project f to the ≥3 output dimensions corresponding to d⊥,
subtract a linear map, and factor through four input bits.
All nonzero scalar components bent is again impossible by
the fiber-integrality argument (16+4·odd)/2^m for m≥3.

### Both extras outside, and d=0: impossible

For shifts other than their mutual projection a*=u+v, every
graph point pairs with either extra at most once, so each m_a
has at most two missing outputs. (For a*=0 omit the exceptional
shift.) With d=0 a one-hole distribution is impossible: the
one missing and one duplicated symbol would be equal by the
XOR rule. A two-hole distribution must have two distinct
duplicated symbols; a thrice-occurring symbol would cancel
mod2 and leave XOR of two distinct missing symbols nonzero.
Thus Σ_y(m_a(y)−1)^2≤4 for all nonexceptional shifts,
and Parseval gives Σ_{b≠0} C_b(a)^2≤4·16·4=256.
At the exceptional shift, at most three outputs missing; the
worst distribution has the entire excess3 at one output, yielding
Σ_y(m_a(y)−1)^2≤12 and Σ_{b≠0} C_b(a)^2≤768.

On the other hand d=0 makes every scalar component have even
Hamming weight, so its Walsh sums are all multiples of4.
They have average squared value 32 (Parseval). For squared
values t∈{0,16,64,144,...}, (t−16)(t−64)≥0.
The average variance of t around32 is therefore ≥512; equality
would require every t∈{16,64} with exactly 32/3 of the 32
frequencies carrying 64, impossible. By Fourier Parseval the
variance is Σ_{a≠0} C_b(a)^2, which is a multiple of64 because
all autocorrelations are divisible8. Thus it is ≥576 for all
15 nonzero b.

Summing gives incompatible inequalities:

    8640 = 15·576 ≤ Σ_{b≠0,a≠0} C_b(a)^2
         ≤ 30·256 +768 =8448.

The remaining d≠0 branch is excluded below.

### Both extras outside, and d≠0: also impossible

First establish a standalone scalar lemma:

**Lemma.** No odd-weight Boolean function on F2^5 has all 31
nonzero autocorrelations of absolute value4.

Suppose otherwise. Let W(t) be its Walsh sum. Every W(t) ≡2 mod4,
since the Hamming weight is odd. Fourier Parseval twice gives
Σ_t W(t)^2=1024 and Σ_t W(t)^4=32(32²+31·16)=48640.
Writing W(t)^2=4+32j_t, each j_t is one of 0,1,3,6,10,…
(the triangular numbers). The moments give Σ j=28, Σ j²=40,
so Σ j(j−1)=12. Any j≥6 is impossible, exactly two j=3
are required, and exactly 22 j=1, leaving eight j=0.
Thus W² takes values 4,36,100 with multiplicities 8,22,2.

Set ε(0)=1 and ε(a)=C(a)/4 for a≠0; every ε is ±1 by
hypothesis. Its Walsh sum at t is (W(t)^2−32)/4+1,
namely −6 on a set A of eight frequencies, 2 on the other
frequencies except a set B of two frequencies where it equals18.
By inverse Fourier, for a≠0,

    Σ_{t∈A} (−1)^(a·t) = 2 Σ_{t∈B} (−1)^(a·t) −4 ε(a).

For the 16 choices of a where the two B-term signs cancel
(their frequencies are distinct), this forces the Fourier sum
of A to be ±4. They contribute 16·16=256 to its squared
Fourier norm. But at a=0 the sum is8 and contributes64,
contradicting Parseval Σ_a |Σ_{t∈A}(−1)^(a·t)|²=32·8=256.
This proves the lemma.

Now return to nonzero parity vector d of the graph. There
are exactly eight nonzero b with b·d=1. Each scalar b·f has
odd weight. For every nonexceptional a, at most two outputs
are missing, so |C_b(a)|≤8 and C_b(a)≡4 mod8,
forcing |C_b(a)|=4. The lemma implies each of these eight
components has at least one shift where |C_b(a)|≥12.
The only possible shift is a*=u+v, the extra-extra projection,
and at most three misses there imply precisely |C_b(a*)|=12.
If a*=0 we already have contradiction. Otherwise the contribution
of the eight odd components alone to Σ_b C_b(a*)² is
8·144=1152, but the three-miss Parseval bound from the previous
section (which did not depend on parity) is 768. Contradiction.

**Conclusion:** no difference basis of size50 consists of
a full 4-dimensional vertical subspace, a complete 32-point
graph transversal over the opposite quotient coset, and two
additional points. Every placement of the two extra points
and every graph function, including nonlinear ones, is excluded.
The odd scalar lemma is exact, not a computational observation.
This does not exclude other architectures or unrestricted 49-column codes.

## 3. Strengthen cubic APN proximity to at most 29

Suppose a 50-point difference basis contains exactly 30 graph
points, with 20 extras E. Pick an omitted graph point g. In the
preceding hole accounting, let h count extras e such that e+g is
a hole, and p count pairs of distinct extras whose sum is in
D=(G+G)\{0}. The actual basis loses those h cross representations
and wastes those p pair representations (the latter do not touch
holes). Hence

    h+p ≤ 20·17+C(20,2)−527 = 3.

Each of the other 20−h extras determines a unique unordered
pair {u,v} of distinct graph points with u+v=e+g.
Uniqueness holds by the APN derivative calculation. Neither endpoint
equals g, since that would imply e∈G. These pairs are distinct
edges on the 31 vertices of G\{g}, because distinct extras have
distinct e+g. Two edges sharing a vertex imply the corresponding
extras sum to a graph pair, i.e. an element of D. Therefore the
number of unordered intersecting edge pairs is at most p.

For vertex degrees d_v, that number equals Σ_v C(d_v,2),
and C(d_v,2)≥d_v−1 for each d_v>0. Thus

    p ≥ 2(20−h)−31 = 9−2h.

Combining gives 9≤2h+p≤2(h+p)≤6, contradiction.
A difference basis containing ≥31 graph vertices was excluded in
Section 1, so the intersection is at most29. The same assertion
holds for any affine image of G, since affine maps preserve the
difference-basis property (apply their inverses to translate the
graph and basis simultaneously).

Limit: at 29 graph points, 21 extras allow 40 wasted
representations, so the same degree estimate no longer closes.
