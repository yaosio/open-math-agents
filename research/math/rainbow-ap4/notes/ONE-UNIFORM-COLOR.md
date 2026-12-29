# One uniform color suffices, with no assumptions on the other three

**Ordinary theorem.** There is an absolute ε>0 such that for all sufficiently large primes, any balanced four-coloring with one color indicator whose centered U³ norm is at most ε contains a rainbow AP4. In particular, a counterexample sequence cannot have even one asymptotically U³-uniform class.

This complements the earlier relative split criterion: three of the classes can be arbitrarily structured.

## Proof

Write a,b,c,d for the four indicator functions, α=Ea, and u=b+c+d=1−a. Put β=Eu and ρ_b=Eb, ρ_c=Ec, ρ_d=Ed. Suppose η=||a−α||_{U³}. Then ||u−β||_{U²}≤η (monotonicity of the Gowers norms).

Average over oriented 3APs, including zero difference, with positions i=1,2,3. Let R3 be the probability that the three terms are colored B,C,D in some order, and let M3 be the sum of the three monochromatic 3AP probabilities in B,C,D. Pointwise inclusion–exclusion gives

    R3 = E[u_1 u_2 u_3]
         − ∑_{i<j} ∑_{h=b,c,d} E[h_i h_j u_k] + 2 M3,

where k is the missing position. Indeed if all three colors are from U, the expression is 1 for three distinct, 0 for exactly two equal, and 0 for all equal (1−3+2). If some term is outside U, every expression vanishes.

Replace u by its mean in the first term using three telescoping steps and in the nine pair terms using one step each. The ordinary three-term generalized von Neumann U² inequality bounds each step by η. Distinct positions are pairwise independent, so

    R3 >= β³ − 3β∑_h ρ_h² + 2 M3 − 12η
       = −β∑_{h<h'}(ρ_h−ρ_h')² + 2 M3 − 12η
       >= 2 M3 − 12η − 3/p².

By the standard Varnavides consequence of Roth's theorem there is an absolute κ>0 such that every subset of Z_p of density ≥1/5 contains at least κ p² oriented nondegenerate 3APs for all sufficiently large p. All three classes have density ≥1/5, so M3≥3κ. This is not a finite-range argument; κ is independent of p.

Now consider AP4s whose first color is A and whose final three colors are B,C,D in any order. For each of the six orderings of B,C,D replace a at position 0 by α using the four-term generalized von Neumann U³ inequality. Thus their total normalized count is at least

    α R3 − 6η >= α(6κ−12η−3/p²) − 6η.

For sufficiently large p, α≥1/5 and 3/p²≤κ. Using α≤1 and η≤κ/36, this last expression is ≥κ−18η≥κ/2>0. Hence ε=κ/36 suffices. Every counted progression is nondegenerate automatically.

The result requires neither U³-uniformity of B,C,D nor simultaneous relative uniformity of two color splits. It uses standard Gowers inequalities and Roth/Varnavides, not a proof that every coloring has such a class. All four classes being genuinely U³-structured remains a serious obstruction.
