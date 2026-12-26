# Uniform free exits for all-even local squares with abundant positive tail symbols

Assume K even, a=K-5, A=a+2, C=a+3, D=a+4. The input X=(a,0,T) has sole0, and T uses 1,...,a. For the even-K synchronized square take donor β=K/2-2 and edit its first two occurrences to C and0 respectively. **Restriction for simultaneous global orbit disjointness:** each positive ordinary symbol occurs at least five times after these edits; equivalently T has at least seven β and at least five of every other positive symbol. There is no restriction on their order.

Suppose the fixed local square has W00 uniform at one even and one odd q (so the standard X/Y pair attaches), and W11 at phase1 has the prescribed buffer ones+e_C-e_0. This is the finite segment theorem under verification separately. At this state the word is (0,T*,A), with C preceding the new sole remaining 0 in T*. Change its head to A:

    V=(A,T*,A), star(anchor 1,depth 0).

Missing a+1 and D have witnesses a before final A and C before0. The exact transfer is +e1-e_C; V is free, hence its constant star is safe.

Now change V's first A to C:

    E=(C,T*,A), uniform.

This is still free: final A, the ordinary a, and C before0 are retained. The edit difference is +1; common translation +2 makes the old head A+2=k-1 and new head C+2=0, so the transfer is +e0-e1, yielding uniform directly. Unlike the V1/U route, this direct exit additionally works for unrestricted K10 and K12 donor families (checked by exact marker automata). The positive-rich restriction below works uniformly in K.

## Exact simultaneous orbit disjointness under the positive-rich restriction

Both V and E have every positive ordinary symbol 1..a at least five times, and exactly four exotic positions outside 1..a: first head A or C, internal C, sole0, and final A. The target V has combined capacity three for head A and successor C; target E combined capacity two for head C and successor D.

Consider an arbitrary twisted cut of a V/E word to another V/E word. If cut head h is an ordinary symbol, translation sends every copy of h into target head or its successor, depending on which side of the cut it lies. At least five copies cannot fit in the target's combined capacity <=3. Thus h must be one of A,C,0.

- h=A to target E: if at original head, translation +1 shifts all ordinary symbols upward, so none supply target ordinary1. If at final A, the whole preceding prefix shifts +2, with the same absence. At most four exotic letters can supply 1, contradicting its required multiplicity five.
- h=A to target V: the literal zero cut on V is trivial; a nonzero cut at final A shifts the preceding prefix +1 and similarly cannot supply five ones.
- h=C to target E: translation zero. A nonzero cut would make its original predecessor the target's final letter after incrementing it, so that predecessor must be A-1=a+1; but V/E contain no a+1. The only remaining case is literal zero cut at E's head.
- h=C to target V: translation -1. A nonzero cut requires original predecessor A, hence C immediately following original V head (the only A not at the end). The prefix then has only that head and the suffix ordinary symbols are translated -1, so none can supply target ordinary a. Zero cut at E head C translates every ordinary symbol -1 with the same problem. Again four exotic positions cannot supply multiplicity five.
- h=0 to target V/E: translation -3 or -2. All ordinary symbols are translated downward by at least one, by either prefix or suffix rule; none can supply target ordinary a (negative wrapped values lie above a). Same multiplicity contradiction.

Thus V/E each have unique canonical orientation, full F-period KN, and disjoint orbits across both families and all selected T.

It remains to exclude coincidence with W11, since W11 is free but has nonconstant buffer. W11 has exactly four exotic positions outside 1..a: head a+1, leading0, internal C, additional0. Every positive ordinary symbol remains abundant. In any cut to target V/E, an ordinary cut head again contradicts the combined capacity. If h=a+1, its unique head cut is zero, translation +1 or +2 shifts up all ordinary symbols and cannot supply five ones. If h=C, target V would require predecessor A (absent W11), while target E requires predecessor a+1, forcing C in second position, but W11 second letter is0. If h=0, net shifts are downward by at least one, so cannot supply five copies of a. These exhaust W11 support. Other square tags and X/Y are nonfree, so cannot collide with free V/E. The local six-family disjointness is independently proved.

Therefore the local square supplies one connected core component per such T with a uniform free exit, consistently across all chosen inputs of this positive-rich sole-zero family. It is not yet connected to all other free exits or the broad rich chart globally; and arbitrary sparse positive tails remain open at K>=14.

A key advantage of this restriction is that it preserves arbitrary T orders and arbitrarily large sole-zero families, unlike a fixed prefix. It directly addresses an obstruction not covered by the earlier rich maximal-head theorem, which required many zeros as well.

## Finite independent supporting controls

agent_even_exit_overlap.py tests the unrestricted V/E exit with the exact marker-stage language algorithm. It passes K6,8,10,12 but exhibits genuine V/E collisions for K14 and larger, so unrestricted generic exits are not asserted. The abundance proof above is an exact symbolic restriction removing that conflict without relying on sample lengths.
