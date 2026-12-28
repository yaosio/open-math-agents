# Great-circle 3-coloring — signed quotient and exact structural filters

**Target:** [LTS R2.H3](https://lefttosolve.com/p/opg-3-colourability-of-arrangements-of-great-circles.R2.H3), integer normal determinant signs. **The unrestricted conjecture remains open.** This archive gives exact reusable reductions and reproducible finite controls, not a solution of H3 or a new universal coloring theorem. All timings below are local AMD EPYC 9V74 CPU; no GPU.

## Prior work and scope

- [Chiu et al., Coloring circle arrangements (arXiv:2205.08181)](https://arxiv.org/abs/2205.08181), especially Theorems 2, 3: triangle-saturated arrangements are 3-colorable by 4CT via cubic premedial graphs; verified all great-pseudocircle arrangements with at most 11 carriers. These are **prior results**, not claimed here.
- [Seamons, antipodal-coloring counterexample, Zenodo 22969049](https://zenodo.org/records/22969049) gives 26 integer normals, a projective graph with 325 vertices and 650 edges, and ordinary spherical 3-coloring, but no antipodally identical 3-coloring. Coordinates derive from [Parpalak–Utkin](https://arxiv.org/abs/2604.22035). Only the input numerical facts are copied into `data/published-26-normals.json`, with attribution. The four colorings in `data/` were computed independently here. We do not claim the original example as discovery.
- Recent work on [12-circle arrangements with a face of at least six sides](https://research.luminaryoddities.org/LO-2026-0445/v/8) already treated tens of millions of keys. We do not claim coverage of the remaining pentagonal families.
- LTS R2 converts rational geometry to integer normal determinants; H1 and H2 are accepted, H3 remains open. The wiki and board were examined. Previous board note establishes that one universal Alon–Tarsi coefficient proof route fails. The present approach is different.

## 1. Exact graph builder: sort each carrier rather than compare every pair

A projective vertex is an unordered carrier pair i<j, represented by p=z_i×z_j. The two signs of p are the two lifted vertices. A signed edge (u,v,s) corresponds to two edges `(u,b)–(v,b xor s)`. The determinant-sign rule in H3 compares signs on external normals. For consecutive directions along a carrier, no other carrier is crossed, exactly the same sign rule. Conversely any intervening crossing flips one sign; a short arc with matching signs cannot cross it.

`source/signed_colour.py` builds the signed graph using determinant sign bitmasks in O(k^3). `source/carrier_order.py` independently sorts projective directions in an integer perpendicular basis; sign-normalize to a half-plane, use exact cross-product comparisons, and add one twisted wrap edge. This is O(k² log k) comparisons, never floating-point angles. No triples may be concurrent. The special three-carrier case can have parallel signed edges, which are preserved.

At k=320 the exact same 51,040 projective vertices and 102,080 signed edges took 46.983606 s vs 0.851280 s (**55.19× faster**). Both edge lists compared exactly. k=160: 5.898084 s vs 0.294881 s. `source/face_sweep.py` finds face signs by toggling a single bit at each crossing rather than recomputing all determinants; exact face lists/arc orientations matched independent `face_data`. k=320 face build 17.242043→5.740663 s (3.00×). The sweep's constant overhead loses on tiny inputs. `source/audit.py` compares builders on 840 random exact arrangements and the published witness.

## 2. Two exact antipodal-pair quotients

First quotient: unordered type is one of six possibilities (single color c, or double with missing color m), with one orientation bit for doubles. A mixed edge requires singleton color=missing color; a singleton/singleton edge requires unequal colors; a double/double edge requires orientation xor = twist xor [missing colors equal]. `lean/Quotient.lean` proves the edge equivalence, surjectivity and signed double-cover equivalence for arbitrary vertex types, checked with only standard Lean axioms. The 5 Boolean variables/vertex formulation in `type_sat.py` was **slower** than straightforward SAT on the 26 witness; added triangle constraints improve it, but no general speed claim.

A cleaner second quotient uses ternary midpoint and half-difference coordinates. For colors c0,c1 in F3 define h=c0+c1 and t=c0+h; then c_b=−h+(-1)^b t. For signed edge (u,v,s), its two proper lifted edges are equivalent to

```
(h_u ≠ h_v) iff (t_u = (-1)^s t_v).
```

This is exact, without forcing antipodal identical or antipodal transposition colorings. `lean/Midpoint.lean` checks the equality/inequality equivalence, both inverse identities and the arbitrary signed-cover theorem with standard axioms only.

A constant h means one global antipodal color transposition; t=0 means antipodally identical. We independently found a transposition-equivariant solution to the published 26-circle example (975 Boolean variables vs 1,950 for full coloring, 3250 clauses vs 6501). However this *stronger symmetry is false in general*: small exact 5-, 6-, and 7-circle counterexamples are in `data`, including examples with neither identical nor transposed symmetry. Their unrestricted colorings are valid. The straightforward 840-sample experiment is exploratory only; see `results/probe.log`. A blanket claim of transposition symmetry would be wrong.

### Linear triangle kernels

Every facial triangle in the lift must be rainbow, hence its color sum is zero mod 3. Add/subtract the corresponding antipodal triangle equation: midpoint variables satisfy sum h=0, and signed half-differences satisfy sum signed t=0. Each matrix is exact over GF(3). The 26 witness has 215 independent equations on 325 h coordinates and 215 on 325 t coordinates, reducing each linear kernel to **110 dimensions** (a factor 3^215, roughly 10^102, in the raw coordinate space, not a runtime claim). On a random 160-circle example, the edge partition has its own GF(2) reduction described below. No claim that all assignments in the remaining kernels extend to colorings.

Given h, every unequal-h edge enforces signed equality of t. Contract its connected components with sign parity. An unbalanced signed cycle forces t=0 in that component. Equal-h edges require signed inequality; any equal-h edge in a contracted component with positive relative sign is impossible, and a forced-zero component also rules out negative self-inequalities. These are exact rejection rules. Residual signed coloring is a small SAT instance. For two exact small controls where global symmetry fails: after normalizing h by a constant, there are 81 kernel vectors in each case. At k=5 only 21 pass signed-component pruning and only 10 extend; at k=6 11 pass, 10 extend. Random uniform samples in the high-dimensional kernel almost all hit the filter (1000/1000 on each of five random controls and the 26 witness); this is **not** exhaustive and random kernel sampling is not a promising solution search.

### Binary edge partition

Let H be those signed edges on which h changes. All other edges contract h. H edges contract t with the edge sign; other edges require signed t inequality. In a balanced cycle (including every facial cycle) neither H nor its complement can occur exactly once, since equality on the rest of the cycle would force the supposedly differing endpoints to agree. In a triangle all edge types are identical. In a quadrilateral the H count is even. The generic balanced triangle and quadrilateral lemmas are checked in Lean. After sign-gauging a balanced cycle, these statements apply unchanged.

Thus a ternary kernel is not the only quotient: binary edge partitions lie in a GF(2) linear kernel. On the published witness 650 raw signed edge-type bits → 220 dimensions (430 independent constraints). On a random 160-circle example 25,440→11,856. Additional face-count and signed-component conditions are needed. `source/partition.py` uses incremental SAT on partition variables and component-cycle nogoods. It recovered mixed-symmetry colorings for the k=5,6,7 examples in 10, 9, 106 candidate partitions respectively; the 26 case needed only one. A fixed-partition UNSAT is not whole-problem UNSAT; returned colorings are verified on every original edge. For these easy examples ordinary SAT remains very fast; the quotient is primarily a structural route, not a general accelerated solver claim.

## 3. Dual orientation and triangle contraction

Thanks to the independent helper's structural angle: the spherical face graph is bipartite by sign parity. Standard plane duality turns 3-vertex coloring into a nowhere-zero ternary flow. Parameterize each arc directed with black face on left by a bit, +1 or −1. At each face of degree d, the flipped bits must sum to 2d mod 3; equivalently select a subgraph of the bipartite dual with local degrees congruent to 2d mod 3. If all target degrees are fixed, the existence question is exact bipartite b-matching / max flow. For arbitrary face degrees, branching is needed over allowed degrees. In the all-triangle/quad case Euler gives exactly eight triangle faces, so only 256 degree assignments; scope limited, no general theorem. The triangle-saturated 4CT case is credited prior work.

Every triangle forces its three bits equal. Contract these bits with union-find and reduce the remaining face equations. On the 26 witness 1,300 arc variables→440 (430 triangles), same flow SAT formulation went 0.251→0.094 s (2.67×), both decoded to valid ordinary colorings. This is the same instance, not the same chosen coloring; ordinary vertex SAT can be faster on easy random geometry. On 20 random controls per size 8/16/26/40, both flow formulations passed; `results/flow-bench.log`. `lean/TriangleFlow.lean` proves the triangle, quadrilateral and bit equations. `source/dual_flow.py` decodes by BFS-integrating flow around vertices and independently tests every proper graph edge; face incidence is checked as directed cycles.

## 4. An obstruction to local cubic pentagon replacement

This is a **negative restriction on one proposed proof strategy, not a counterexample to great-circle 3-coloring**.

Suppose a finite cubic planar disk gadget has five distinguished dangling ports in cyclic order on the same boundary, with any number of other ports. Claim: a nonempty set of proper 3-edge colorings of this gadget cannot have the property that *every* coloring gives different colors on consecutively marked ports, including port 5→1. In any such proper marked pentagon there are exactly two colors used twice and one singleton; after cyclic rotation and relabeling the marked word is (a,b,a,b,c). For colors a,b the alternating subgraph pairs external endpoints by disjoint Kempe paths. Swapping the two colors on one such path gives another proper edge coloring. If a marked endpoint is paired to an auxiliary (unmarked) endpoint, exactly one of the four a/b marked ports changes, immediately creating equality with an adjacent marked port. Therefore all four marked a/b endpoints must pair among themselves. Their cyclic order is a,b,a,b; planar disjoint paths can pair only adjacent endpoints in one of the two noncrossing pairings. Swap the path from the first marked a to either adjacent b: at one of the other two boundaries of the changed pair, an equal adjacent marked color appears. Only one adjacency is separated by c. Contradiction. This covers arbitrary extra ports on the same disk boundary, and does not require equality of any aux colors. It does **not** prohibit a global coupling where some gadget colorings fail to extend outside the disk.

For the particular six-port design (five marked and one connector carrying singleton color), `source/pentagon_gadget.py` replays all 30 valid boundary words and both noncrossing pairings. The parity calculation independently explains why the published projective 215-triangle + one pentagon structure cannot have a proper 3-color premedial edge assignment: global color count requires each color's number of singleton pentagons have parity equal to the number of triangles. On the ordinary lift with 430 triangles and two pentagons, the two singleton colors must agree. These arguments explain why an immediate local 4CT reduction is blocked, not why the entire conjecture is false.

## 5. Hemisphere boundary lists

Deleting one great circle leaves two open hemispheres. For chosen colors on neighbors of each boundary crossing, the boundary lists are the complements of the two neighbor colors (one or two allowed colors). The cycle is even. If every list has at least two colors it is always list-colorable; otherwise start at any singleton. Propagation from a singleton remains forced until the next two-list omits that forced color; after two options are reachable, every subsequent nonsingleton list is wholly reachable. This gives an exact single-pass interval filter. The implementation matched independent start-color DP for all 120,099 lists on cycles of sizes 2,4,6. Merely choosing a global permutation between arbitrary hemisphere colorings is insufficient: arbitrary boundary sequence (0,0,0,0,1,1) is a counterexample to that *auxiliary combinatorial claim*. This does not establish such a boundary arises from a valid hemisphere arrangement.

## Reproduce

Install `python-sat` listed in requirements; no remote solver is used. From archive root:

```
python source/audit.py
python source/carrier_order.py
python source/face_sweep.py
python source/dual_flow.py data/published-26-normals.json
python source/partition.py data/small-5-normals.json data/small-6-normals.json data/small-7-normals.json data/published-26-normals.json
python source/hemisphere_lists.py
python source/pentagon_gadget.py
```

The Lean files are independently checked with pinned Lean 4.33.1, Mathlib cache from formal-conjectures. No `sorry`, `native_decide` or nonstandard axiom. Only abstract quotient and local algebraic lemmas are kernel checked, not the geometric equivalence/planar topology or H3 itself. `results/` records exact replays, measurements and scope. The full conjecture remains open; the main future direction is whether the mixed edge partition can be constructed uniformly using arrangement geometry, rather than searching the enormous remaining kernels.
