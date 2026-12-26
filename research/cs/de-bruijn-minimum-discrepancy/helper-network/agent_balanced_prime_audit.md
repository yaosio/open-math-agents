# Independent audit of the relaxed balanced integrated difference construction

Audits agent_bwt_rank_phase.md, especially the all-primes p>5000 extension.
No prefix-safe/queue claim follows from this audit.

## Scaling classes

For p≠3, the triangle map (a,b)↦(b,−a−b) has triangular
cycles everywhere except fixed (0,0). Thus there are (p²−1)/3
triangles. A nontrivial scalar stabilizing a triangle must rotate it;
its order is exactly three. For p=2 mod3 no such scalar exists, hence
(p+1)/3 free scaling classes. For p=1 mod3 the two primitive cube
roots give exactly two special classes represented by (a,ωa,ω²a).
Each has (p−1)/3 triangles. Subtracting them leaves

    ((p²−1)/3 − 2(p−1)/3)/(p−1) = (p−1)/3

free classes. The special assignments r_ω=1/(ω−1) and phases
r_ω a, r_ω ωa, r_ω ω²a are consistent under rotation, increment by
the directed differences, and yield every nonzero phase exactly once
per class.

Zero class (0,b,−b) and AP class (s,s,−2s) are each free, have
p−1 distinct triangles, and are disjoint. Their initial phase counts
are respectively 3 of each nonzero and no zeros; 2 of each nonzero
and p−1 zeros. Each other free class with all nonzero assigned phases
contributes 3 of each nonzero. The total including specials is exactly
p of each nonzero for either prime residue class; fixed00 contributes
the final zero.

## Hub and bridge configurations

Choose primitive g and r0=1/(g−1). Hub triangle differences
(a,ga,−(g+1)a) give successive phases r0a, g r0a, g²r0a.
All are nonzero and the first two vertices are hubs linked by
multiplication by g. Thus there is a single hub component.

For each required ratio r∈{1,r_ω,r_ω²-root} (the latter notation
means the independent ratio 1/(ω²−1)), put t_r=(r+1)(g−1).
Starting a triangle of differences (a,t_r a,−(1+t_r)a) at phase
ra gives phases ra,(r+1)a,g(r+1)a. All nonzero; the second vertex
has phase/difference ratio r0. Every ratio-r vertex therefore attaches
to the hub by scaling a. Ratios and coefficients r+1 are nonzero
and pairwise distinct for p>7 (r_ω=1 would imply ω=2 and p=7;
r_ω=−1 would imply ω=0).

If the generic ratio t of a free class is not fixed by rotation,
we can select a starting orientation whose b/a is not −r0−1.
Otherwise every rotating ratio would be the same, necessarily a cube
root, making the class special or the triple all-equal, impossible.
The remaining free classes therefore have valid all-nonzero phase
assignments touching hubs.

## Exact forbidden generator count

Rotations send a ratio t to ψ(t)=−(t+1)/t and ψ²(t)=−1/(t+1).
For p>5000 primitive roots never equal 0,1,−1 or primitive cube roots.
The AP orbit requires two additional exclusions (−2,−1/2).

For each of at most three bridge ratios:
- t_r=−1, any of the three AP ratios, or two cube roots: ≤6 roots
  of nonzero affine polynomials; t_r=0 already excluded.
- Equality t_r=g,ψ(g),ψ²(g): ≤1+2+2=5 roots. After clearing
  denominators the latter two equations have nonzero quadratic coefficient
  r+1. The first is either a nonzero affine equation or a nonzero
  constant equation.

For each distinct pair of bridge ratios, t_r=t_s is impossible
because their coefficients differ and g≠1. The remaining collision
conditions are t_r=ψ(t_s),ψ²(t_s); each is a nonzero quadratic with
leading coefficient (r+1)(s+1), at most 4 roots total.

Hence ≤2+3(6+5)+3·4=47 forbidden g values. The elementary
prime-power product φ(n)²/n≥1/2 follows because each factor
q^(e−2)(q−1)² is ≥1 except possibly q=2,e=1, where it is 1/2.
Therefore for p>5000, φ(p−1)≥sqrt((p−1)/2)>47, so some
valid primitive root exists.

## AP/zero phase trade and connectivity

Modify zero-difference triangle b=A from phases (A,A,2A) to (0,0,A).
This adds two zeros, removes one A and one 2A. Modify AP triangles
s=A/3 and s=2A/3 from (0,s,2s) to (s,2s,3s): their two zeros
are replaced by A and 2A. Both AP scales are nonzero, distinct and
neither is A. Counts are unchanged.

Each unmodified zero triangle touches ratio1 at (b,b); each AP,
including changed ones, touches ratio1 at one repeated s vertex.
The changed zero triangle touches fixed00 at (0,0) and unmodified
AP scale A at (A,0). Bridges connect ratio1/special components to
the hub. Therefore all triangle cycles and the fixed loop belong
to one connected balanced directed graph of augmented (difference,
physical phase) vertices. Euler traversal of this graph gives a
balanced physical W, all ordered difference pairs exactly once.
Connected balance suffices for directed Euler traversal (a finite
balanced graph with weak connected support is strongly connected).

**Verdict:** the stated relaxed theorem for every prime p>5000 is
sound, by the audited argument. It proves a balanced connected
difference lift, not minimum discrepancy or a uniform contact metric.

## Concrete prefix scheduling limitation

The modified zero triangle plus fixed loop can start the desired
pure-zero run. The local initial path 000,A is prefix-safe in the
constant-interior metric: zero leads all other counts by at most
three and nonzero counts differ by at most one.

But consider an obvious whole-cycle splice order. Start at (0,0)
with fixed00 loop, then take the modified zero triangle's first
edge to (A,0). Now traverse the *whole* unmodified AP triangle
s=A at (A,0). Its emissions are 0,A,2A, after which the walk has
returned to (A,0). Any next outgoing edge emits phase0. Thus this
otherwise valid Euler splice order emits

    0,0,0,A,2A,0

before any untouched letter. For p≥5 it already contains four
zeros and zero occurrences of untouched letters, so discrepancy
is at least four. The relaxed phase trade demonstrably does not
make arbitrary whole-cycle splicing prefix-safe. A successful
ordering must exit AP early, e.g. after reaching ratio1 vertex
(A,A), then interleave other cycles before returning to phase0.

This is a scheduling obstruction to the naive implementation,
not an impossibility result for all Euler orders of the phase
graph. The finer augmented count-height graph remains the
necessary object for a discrepancy-three proof.

## Additional structure relevant to prefix-safe scheduling

For a generic triangle orientation t=b/a starting at r0a, put
A=g r0. Its three phase/difference ratios are

    r0, R1(t)=A/t, R2(t)=−(A+t)/(1+t).

Both R1 and R2 are injective on their allowed domains. Neither
equals r0 except in the reserved hub class: R1=r0 forces t=g,
R2=r0 forces t=−(g+1)/g=ψ(g). Thus each other generic class
has a unique hub role.

A cross-role ratio match R1(t)=R2(s) occurs exactly when

    s=F(t)=−A(1+t)/(A+t).

The fractional linear map F is an involution: its matrix
[[-A,-A],[1,A]] has square A(A−1) times the identity. A and A−1
are nonzero. Therefore, among chosen generic class orientations,
nonhub overlaps can occur only in paired classes t↔F(t) (including
self-pairs), apart from contacts with the finitely many exceptional
bridge/zero/AP/special ratios. If a generic class is unpaired and
avoids those exceptional contacts, each of its scaled triangles is
a literal three-edge leaf excursion returning to its own hub.

Any contiguous run of four such leaf excursions at the same hub
emits the same hub phase at least four times in twelve letters,
with at most nine other distinct phases. For p>10 some letter is
absent; this violates discrepancy3. Consequently a prefix-safe
Euler traversal cannot simply serve a large collection of unpaired
leaf triangles successively at a hub. It must have enough nonleaf
departures to separate them into runs of at most three. Choosing
orientations to create many F-pairs, or exploiting additional
interleaving through exceptional ratios, is a structural scheduling
requirement. This does not contradict the relaxed theorem, and no
universal safe Euler ordering is established by it.

### Paired generic classes automatically supply primitive-generator rounds

For distinct chosen generic classes with ratios t and s=F(t), switch
the successor pairing at all shared second/third vertices. From hub
of difference a, the t first edge reaches second context at ta,
which is the s third context at scale

    b=−t/(1+s) a = (A+t)/(A−1) a.

Take the s third edge to its hub b. Next take the s first edge and
switch to the t third at scale

    c=−s/(1+t) b = A/(A+t) b
      = A/(A−1) a = g a.

Thus the first/third edges of this pair form one primitive-generator
hub circuit of length 4(p−1), visiting each hub twice. Starting with
hub phase x=r0 a, its four-step emissions in each iteration are

    x, gx, Bx, gBx,     B=(A+t)/(A−1),

and the next iteration advances x to gx.

The remaining middle edges form the complementary circuit. A t
middle edge from second context at scale a leads to the s second
context at scale b'=−(1+t)/s a; an s middle edge leads back to
a t second context at scale

    a'=−(1+s)/t b' = ((1+s)(1+t))/(st) a = g^(-1) a.

This is one alternating circuit of length 2(p−1). The two circuits
use all edges of the two classes exactly once. The first circuit
emits each nonzero phase four times, the second twice, and neither
emits zero (consistent with free class phase counts).

This decomposition potentially provides a structured collection
of long hub rounds through which leaf triangles can be interleaved.
It does not by itself ensure discrepancy three: the hub round alone
emits four copies of a nonzero phase and no zeros. Zeros and
remaining triangle phases must be interspersed, and the ordering
of x,gx,Bx,gBx streams must respect the count box. Self-paired
classes t=F(t) are not covered by the distinct-pair decomposition.
