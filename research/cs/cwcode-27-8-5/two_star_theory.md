# A(27,8,5)=32 scout: two fixed stars, at most 16 canonical cases

Official problem: https://lefttosolve.com/cs/p/cwcode-27-8-5
Current public range 31..32, source table https://aeb.win.tue.nl/codes/Andw.html ; 31 lower bound from Aw, Chee, Ling, *Six New Constant Weight Binary Codes*, Ars Combin. 67 (2003), 313-318. The current problem page accepts a positive 32-word answer file (27 chars per line, each weight5, pairwise distance>=8); it explicitly says the upper-bound side is not checked by the program, despite allowing it in statement language. No recent positive solution found on initial literature search. No lease taken.

## Rigorous normalization

Equivalently pack 32 copies of K5 on 27 vertices, sharing no unordered pair. Each vertex lies in at most floor(26/4)=6 blocks; total incidences 160, two below 27*6. Thus either one point has replication4 or two points replication5, all others replication6 ("normal"). The leave graph of uncovered pairs has degree 26-4r(v): normal degree2, deficient degree10 or6. The normal degree sum is at least50 and the deficient degree sum at most12, so some leave edge x-y has both endpoints normal.

The six blocks through x have disjoint sets of four other points and do not contain y. Thus on the 25 points excluding x,y they partition 24 points into six 4-sets R_i and leave one u unused by the x-star. The six blocks through y similarly partition into six 4-sets C_j and leave one v unused. No block belongs to both stars. Every R_i intersects every C_j in at most one point (otherwise the corresponding fixed blocks share a pair).

If u=v, 24 intersection points form a simple 6-by-6 bipartite incidence graph M with every row/column degree4. Its complement is 2-regular bipartite, hence a disjoint union of even cycles of lengths at least4. Up to relabeling rows and columns, there are only four possibilities (partitions of six into parts of size>=2): C12; C8+C4; C6+C6; C4+C4+C4.

If u!=v, there are 23 intersection points plus u (in one C_j only) and v (in one R_i only). M has degree4 except one row and one column of degree3, identifying the positions of v and u. The complement has 13 edges, every vertex degree2 except one degree3 on each side. Both degree3 vertices are in the same component by the parity of its odd-degree vertices. Suppressing degree-2 vertices, that component is either a theta (three internally disjoint paths between the degree3 vertices) or a dumbbell (a cycle at each degree3 vertex joined by a path). The two endpoints are on opposite bipartition sides, so all the joining paths are odd-length; cycles are even-length >=4. In the theta case at most one path can have length1 by simplicity. The other components are disjoint even cycles.

Enumerate by total complement edge count13:
* Theta: paths (1,3,3) plus C6; paths (1,3,5) or (3,3,3) plus C4; paths (1,3,9),(1,5,7),(3,3,7),(3,5,5) alone. Seven types.
* Dumbbell: two C4 joined by edge plus another C4; C4+C8 joined by edge; C6+C6 joined by edge; C4+C6 joined by path3; two C4 joined by path5. Five types.

There are therefore at most 16 cases up to relabeling (x,y may be interchanged). This is an exhaustive structural reduction, independent of any assumed automorphism of the full packing.

## Remaining exact search

Only 20 K5 blocks remain after the two fixed stars. Every new block must pick at most one point from each R_i and at most one from each C_j, otherwise a fixed-star pair repeats. Thus candidate blocks are size-five matchings in the matrix incidence graph, with either:
* common unused point u, optionally adjoined to a size-four matching;
* distinct unused u,v, modeled as edges incident to dummy row or dummy column respectively.

For an intersection point its two fixed-star occurrences leave residual replication cap4; special points have residual caps5 (distinct u,v) or6 (common u). Total residual capacity is 102, while 20 blocks use 100, so exactly two units of slack remain.

A solver can enumerate all such matching-blocks for each of the 16 explicit graph types, impose pair uniqueness and residual replication capacities, and seek 20 blocks. It need not branch over arbitrary permutations of 27 points or over all C(27,5)=80,730 possible 5-sets. Independent replay of the final 32 blocks is trivial. This is a proposed tractable attack, not a measured runtime or solved case.

Stronger normalization: call a normal vertex clean if neither leave neighbor is deficient. There are at most 12 dirty normals and at least 13 clean normals. If no clean-clean leave edge exists, the clean normals each have two dirty normal neighbors, contributing at least26 edges, but each dirty normal has at least one deficient neighbor and leave degree2, so can support at most one such edge, contradiction. Choose x,y to be adjacent clean normals. Then their other leave neighbors u,v are normal as well. Hence the special residual points (common u or distinct u,v) must achieve their full residual capacities 6 or 5 respectively; both slack incidences occur among the matrix intersection points. Solver two_star.py enforces this.
