# Count the uniform metric height quotient at arbitrary order

For constant-interior uniform-contact metric v=(n,0,c,…,c), 0≤2c≤n,
the token transformation from agent_difference_lift.md gives a cyclic
integer vector y of length k, total S=n−2c, with every proper cyclic
interval sum in [−c,S+c]. This section counts exactly those states,
including possible stabilizers of rotation. It does **not** assert a
de Bruijn walk exists.

## Raw-state dynamic program

Let p_0=0, p_k=S, and p_j−p_i be the sum of the corresponding linear
interval. Since complements have sum S−(p_j−p_i), the cyclic conditions
are equivalent to −c≤p_j−p_i≤S+c for 0≤i<j<k; pairs ending at k
follow from the bounds with p_0. After processing a prefix, retain
only its minimum m and maximum M. A new p is legal iff

    M−c ≤ p ≤ m+S+c.

Update (m,M)=(min(m,p),max(M,p)). Start (0,0), append k−1 proper
prefixes, and sum the counts of all terminal states. Every integer
prefix list gives exactly one y and vice versa. There are O(n²)
state pairs and O(n) transitions per pair, so this computes the exact
number R(k,n,c) in O(k n³) arithmetic operations, with no enumeration
of exponentially many vectors. The known n=3,c=1 formula is verified
as a special case.

## Exact rotation quotient (Burnside)

A rotation of order q (q divides k) fixes precisely vectors consisting
of q repetitions of a word of length d=k/q. Its base total s=S/q
must be integer. Since s≥0, proper cyclic intervals across the q copies
are of the form t full base periods plus a proper base interval, with
0≤t≤q−1. Requiring them all in [−c,S+c] is equivalent to requiring
the base intervals in [−c,s+c]: minimum t=0; maximum t=q−1.
Intervals consisting entirely of full periods automatically satisfy
the bounds. Consequently the number of fixed states is
R(d,2c+s,c) for q|S (zero otherwise). There are φ(q) rotations of
order q. Burnside gives

    Q(k,n,c) = (1/k) Σ_{q|gcd(k,S)} φ(q) R(k/q,2c+S/q,c).

The ordinary arithmetic convention gcd(k,0)=k handles S=0 including
all rotation stabilizers; when S=1 every nonidentity rotation is free.

An independent brute-force check of small k,n,c in
general_uniform_height_count.py confirms both formulas. This is an
exact polynomial-time estimate of the allowed height state and symmetry
space for any k and n in this explicit metric family. Augmented
context/label counts and existence of a compatible single cycle are
additional questions.

## Count augmented quotient vertices and arcs without building the graph

For a fixed emission sequence of length L, a physical state consists
of its initial p values and the sequence. The relative coordinates
evolve as p_i(t)=p_i+C_0(t)−C_i(t); p_0 stays zero. The pair constraint
for i<j becomes the tightened interval

    −c−min_t(C_i(t)−C_j(t)) ≤ p_j−p_i
      ≤ S+c−max_t(C_i(t)−C_j(t)).

Only letters used by the sequence have nonzero count histories.
Assign initial p_a (in [−c,S+c], p_0=0) for each emitted letter and
check these tightened constraints among them. Each unemitted coordinate
then has an individual interval against all assigned letters determined
by its position relative to those letters. Between unemitted
coordinates the original min/max DP applies, with the individual
interval intersected at each step. Sum all initial assignments.
There is no enumeration or storage of height states, even if their
actual number is huge.

The action of simultaneous cyclic rotation on a *nonempty labeled
path* is free regardless of stabilizers of the underlying y: it shifts
the first emitted letter. Thus each quotient path has exactly one
representative with first emitted letter 0, and we sum only over
sequences (0,a_2,…,a_L). For fixed L the procedure is polynomial in k
and n (with exponent depending on L). Vertices of the augmented
difference-lift graph correspond to L=n−1, arcs to L=n. These are full
unanchored counts before connected-walk constraints or any label cuts.

The implementation general_uniform_path_count.py matches the n3 closed
forms for k=4..10 exactly. For n4,c1, k6 has 4,028 quotient vertices
and 16,271 arcs; k7 has 12,820 and 57,515; k8 has 38,820 and 190,851.
Counting them takes under 0.25 seconds each in Python. These are state
space sizes, not estimates of search nodes or proof existence.
