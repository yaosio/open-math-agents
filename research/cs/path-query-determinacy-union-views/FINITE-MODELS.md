# Finite-model approaches: what works and what remains missing

For two directed edge relations \(E,F\), a countermodel consists of agreement on
every view \(\bigcup_{\ell\in S}E^\ell=\bigcup_{\ell\in S}F^\ell\), but a
distinguished pair \(s,t\) in \(E^k\setminus F^k\). All lengths below are
positive. The original problem only quantifies over finite graphs.

## Acyclicity is insufficient

Given any countermodel, finite or infinite, take its direct product with the
ordered set \((\mathbb Q,<)\). In detail, put
\[
 (x,a)\ E'\ (y,b) \iff xEy\ \land\ a<b
\]
and likewise for \(F'\). For every positive \(j\), the \(j\)-th relational power
of \(<\) is \(<\) itself: every increasing pair admits any prescribed finite
number of intermediate rational points. Hence for every positive \(\ell\),
\[
 (E')^\ell((x,a),(y,b)) \iff E^\ell(x,y)\ \land\ a<b.
\]
The same holds for \(F'\), so all views agree and the distinguished pair
\((s,0),(t,1)\) still differs. Both relations, and their union, are acyclic.

This construction does not give a finite acyclic countermodel. A finite strict
order cannot have every positive power equal to itself unless it is empty:
there is a bound on the length of any chain. In particular, proving that an
infinite chase is acyclic is not enough for finite controllability.

## A sufficient finite-quotient condition

Suppose an infinite countermodel admits a group of simultaneous automorphisms
of \(E\) and \(F\), fixing \(s,t\), with finitely many vertex orbits. Form the
finite graph on orbits, placing an edge of each color whenever some
representatives have that edge.

Every path of a single color in this quotient lifts starting at any chosen
representative of its first orbit. Inductively, if the next quotient edge is
witnessed by \(aEb\), transport it by a group element carrying \(a\) to the
current lifted vertex. The transported endpoint remains in the next orbit.
This works independently for either color. Conversely every original path
projects.

To verify view agreement, lift an \(E\)-path of one permitted length to
representatives, replace it with an \(F\)-path of a permitted length using the
original agreement, and project. The reverse inclusion is identical. The
singleton orbit of \(t\) ensures that a quotient \(F^k\)-path from the orbit of
\(s\) to that of \(t\) would lift to a forbidden original path.

More generally, the same proof works for a finite-index equivalence relation
on vertices that is a forward bisimulation for **both** edge colors, with
\(t\)'s equivalence class a singleton. This establishes a useful sufficient
condition, not that every countermodel admits one.

Bounded-depth modal filtration by itself does not establish path lifting.
For example, with a distinguished vertex \(t\), identify all other vertices
merely by their depth-zero labels. Two edges \(s\to a\) and \(b\to t\), with
\(s,a,b\) distinct and different from \(t\), create a quotient two-step path
from the nondistinguished class to \(t\), even though the original graph has
no two-step path. More refined types tracking paths of length at most \(k\)
from \(s\) can preserve absence of the particular \(F^k(s,t)\) path (an edge
from a type reachable at length \(i\) leads to a type reachable at length
\(i+1\)). They still do not automatically preserve all views on every pair.
The missing finite-model proof would need a stronger invariant, e.g. a
finite-index joint bisimulation or orbit-finite witness construction.

## Why deterministic graphs and some local gadgets are insufficient

Consider Francis's views \(\{2\},\{1,2\},\{2,5\}\). For two *total functions*
\(e,f\) on any common set, equality of the singleton length-2 view yields
\(h=e^2=f^2\). Equality of the next view says
\(\{e(x),h(x)\}=\{f(x),h(x)\}\) at each \(x\). If \(e(x)=h(x)\) the set is a
singleton, forcing \(f(x)=e(x)\). Otherwise its unique member different from
\(h(x)\) must also be \(f(x)\). Thus \(e=f\), and every target length agrees.

Nevertheless Francis establishes relational countermodels for target
length 9 (one reported construction uses 154 vertices). Consequently a
restriction to deterministic functions, permutations, or commuting
permutations cannot decide arbitrary relational determinacy. This is a
structural limitation, independent of a search bound.

Also suppose graphs differ only in the outgoing row of a source \(s\) with no
incoming edges in either graph, and share the same edge relation \(R\) on
the remaining vertices. Denote the two sets of successors of \(s\) by
\(A,B\). Their length-\(j\) successor sets from \(s\), for positive \(j\),
are \(AR^{j-1}\) and \(BR^{j-1}\). Equality on any singleton view
\(\{c\}\) implies \(AR^{c-1}=BR^{c-1}\), then by composition equality holds
at every length \(j\ge c\). All walks starting elsewhere are unchanged.
Thus when a singleton \(c\le k\) is present, a countermodel cannot always be
localized to such a source-row perturbation. In particular the above
Francis example cannot be realized this way.

## Exact symmetry reduction

The standalone Lean file SwapSymmetrization.lean reduces two finite
graphs to a single graph equipped with a fixed-point-free involution
preserving all view relations. Given two graphs on the same vertex set, take
their disjoint union and swap corresponding vertices of the two copies.
Conversely any such permutation can transport a graph to a second graph
on the same vertices. The exact theorem uses the original finite
\(\mathrm{Fin}(m)\) definitions of walk, query and determinacy.

This is an equivalence of formulations, not a size bound or decision
procedure. It may help isolate SAT searches or future structural approaches.

## Source and status

Nadime Francis, *Asymptotic Determinacy of Path Queries using Union-of-Paths
Views*, ICDT 2015, Section 5:
https://doi.org/10.4230/LIPIcs.ICDT.2015.44

The counterexample cited above is reported in that published paper; no 154-
vertex adjacency list was reconstructed here. The quotient criteria and
limitations are elementary observations, with no novelty claim. Neither
finite controllability nor the original decidability question is settled.

## Bounded-height special case

The forward-bisimulation criterion above can be made quantitative when
the union of both edge relations has no path longer than h. Color the
distinguished target t uniquely (and s too if desired). Assign to every
vertex its well-founded height (maximum length of a path from it), then
recursively its type: its color plus the set of types of its E-successors
and the set of types of its F-successors. Successors have smaller height,
so the recursion is well-defined also for an infinite model of bounded
height. Equal types give a joint forward bisimulation, and target t is
a singleton class. If there are C colors, a valid crude type bound is
N_0=C and N_(i+1)=C*2^(2*N_i), counting all types through height i+1 by
the two subsets of earlier types. Therefore any infinity-sized model
with a uniformly bounded union-path height h has a finite quotient
of at most N_h vertices. This does not bound h for arbitrary
countermodels, and acyclicity alone (as the rational-order product
demonstrates) is insufficient.
