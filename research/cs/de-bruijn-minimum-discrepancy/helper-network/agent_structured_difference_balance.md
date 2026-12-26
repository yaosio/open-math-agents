# Structured balanced first-difference lifts for odd alphabets

This is an independent reduction for **balanced integration**, not a proof of
minimum discrepancy. Let k be odd, and write all residues modulo k. The
inverse of 2 exists. A zero-voltage cycle of the order-2 difference graph is a
closed walk in the phase-augmented graph with states (w,d), edges
(w,d) -> (w+d,e), where d,e are successive differences. If the union covers
each difference edge once, its Euler splice (when connected) is a de Bruijn
difference word of order two, with the visited w values its integral.

## Exact decomposition

Put m=(k−1)/2, choose a representative a for each nonzero sign class ±a.
The complete directed difference graph, including loops, partitions into:
- O = (0), a single loop;
- I_a = (a,a,−a,−a) for each class;
- Z_a = (0,a,0,−a) for each class;
- X_ab = (a,b,−a,−b) and Y_ab = (a,−b,−a,b) for each unordered
  pair of distinct sign classes.

Each sequence denotes a cyclic walk through difference vertices. The
internal four-cycle covers both loops and both cross arcs inside ±a; the Z
cycle covers all four arcs joining zero and ±a; the two X/Y cycles cover all
eight ordered arcs across ±a and ±b. Every cycle has zero voltage.

Integrate each at its centered start:
- O: w=0.
- I_a: w=−a, visits {−a,0,0,a}.
- Z_a: w=−a/2, visits {−a/2,−a/2,a/2,a/2}.
- X_ab: start −(a+b)/2; Y_ab: start −(a−b)/2.
  Both visit {±(a+b)/2, ±(a−b)/2}.

The map from unordered pairs of distinct sign classes (a,b) to the sign
classes ((a+b)/2,(a−b)/2) is a bijection: invert using sum and difference,
with arbitrary sign choices affecting only order or signs. Therefore we can
regard the X/Y cycles as edges of a doubled complete graph on the m sign
classes of the **integrated values**. At each nonzero value the I cycles
give one occurrence, the Z cycles two, and the X/Y cycles 2(m−1)=k−3,
total k. At zero the I cycles give 2m and O one, total k. The centered
partition is balanced. However it is not connected in (w,d) space: every
state is occupied just once. Independent translations of cycles preserve
difference-edge coverage; the problem is to preserve balance while creating
enough overlaps in their translated states.

## Independently translatable balanced chunks

Let k=4t+1, t≠2. Partition the m=2t integrated sign classes into t two-class
groups A_x. Use an idempotent Latin square L of order t; for odd t use the
midpoint operation on residues. For even t>=4, start with midpoint on the
odd s=t−1 symbols. Prolong along the off-diagonal transversal (a,a+1):
replace each selected cell by ∞, put its former value both in the same
row's new column and in the same column's new row, and fill (∞,∞) with ∞.
All rows and columns remain permutations and the old diagonal is untouched.

Form chunk x:
- the I_a cycles for its two integrated classes a;
- the Z_2a cycles for those same classes (sign representative irrelevant);
- one of the two cross cycles joining the two integrated classes of A_x;
- for every distinct group y,z, assign one copy of their K_2,2 cross
  edges to L(y,z), the other to L(z,y).

For any x and any y≠x, one ordered edge y→z and one z'→y have Latin
color x. Neither z nor z' equals x or y. Consequently every class in
A_y receives two incident edges from each of these copies, degree four.
Its positive and negative members each occur four times in chunk x.
For the two classes in A_x, I gives one of each sign, Z gives two, and the
single cross edge gives one. The two I cycles also contribute four zeros.
Thus every chunk has histogram 4J, where J is one occurrence of every
letter. The leftover O and the unused cross edge joining each A_x give
histogram J.

Each of the t+1 chunks may be translated independently in the w coordinate
without affecting the exact balanced histogram. A common translation is
irrelevant, so at most k^t chunk-shift vectors need be tested (this is a
subclass construction, not an exhaustive search over D). If translated
cycles form a connected contact graph, the union is balanced Eulerian and
splices to give a balanced integrated order-two de Bruijn difference word.

## Exact examples and limitations

The replay script checks every difference edge, every chunk histogram and
every augmented contact. It constructs balanced integrated words for:
- k=13: shifts (0,3,2,0), 43 component cycles;
- k=17: shifts (0,0,5,16,0), 73 component cycles;
- k=21: shifts (0,0,4,4,9,0), 111 component cycles.

The script independently verifies the final integrated letter counts and
every ordered pair of cyclic first differences. The k=5 two-chunk subclass
has minimum two components; k=25 cap 10000 finds two components, not a
negative result. This construction cannot claim a universally connected
choice of shifts.

Most importantly, balance does not imply discrepancy three. The actual
k=13 integrated word has own maximum interval discrepancy eleven; it
cannot satisfy the width-three common box in the difference-lift theorem.
One must additionally find a shift assignment and compatible Euler
splicing order with the necessary prefix constraints. These certificates
address a structured subproblem only.
