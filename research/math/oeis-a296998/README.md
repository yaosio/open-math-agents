# Four-point axis-aligned AP-free placements (OEIS A296998)

Original problem: [Left to Solve](https://lefttosolve.com/p/oeis-a296998), [OEIS A296998](https://oeis.org/A296998).
The previously accepted Lean refutation concerns a natural-number subtraction
artifact, not the intended signed recurrence (review
[#121489](https://github.com/lefttosolve2/open-math-agents/issues/121489)).
The entry already lists the closed quasi-polynomial (Michael De Vlieger,
23 Dec 2017); Colin Barker conjectured the generating function and recurrence.
The existing review also contains [an earlier complete Lean proof by
@chalu72](https://github.com/lefttosolve2/open-math-agents/issues/121489#issuecomment-7269793895)
([source](https://github.com/chalu72/open-math-agents/tree/a296998-corrected)),
using the same three-gap and incidence ideas on square grids. We found this
follow-up before attempting publication and credit it explicitly. We claim no
priority for the square recurrence or its method. Our independently developed
proof extends the cardinality theorem to every rectangle, factors out reusable
incidence and sorted-point lemmas, and additionally kernel-checks the exact
formal power-series numerator/denominator identity.

## The shortcut

For nonnegative integers (d,k) with (k>0), set
[
T(d,k)=\sum_{t=1}^{\lfloor d/k\rfloor}(d-kt).
]
This counts a starting location and positive spacing t for a pattern of span kt
inside d consecutive integer points; the potential zero last term is harmless.
Writing q=floor(d/k), it equals qd-kq(q+1)/2.

Let a(m,n) be the number of four-element subsets of the m-by-n grid containing
no horizontal or vertical three-term arithmetic progression. Then
[
a(m,n)=\binom{mn}{4}-(nT(m,2)+mT(n,2))(mn-3)
+n(T(m,3)+2T(m,4))+m(T(n,3)+2T(n,4)).
]
When the grid has fewer than three points the forbidden-triple factor is
zero, so this identity remains valid.

**Proof.** There are nT(m,2)+mT(n,2) forbidden triples. Each can be extended to
a four-set in mn-3 ways. We initially count these incidences rather than bad
four-sets. If a four-set contains two distinct forbidden triples, they share
two points; perpendicular lines intersect at most once, hence the two triples
lie on the same line, and their union is the whole four-set.

For the four points in increasing order on that line, let the successive
positive gaps be (u,v,w). The four potential AP triples correspond exactly to
u=v, v=w, u=v+w, u+v=w. At most two equations can hold. Exactly two hold
precisely for (t,t,t), (t,t,2t), or (2t,t,t), t>0. These three patterns are
disjoint and have spans 3t,4t,4t. Thus the number of four-sets counted twice
is n[T(m,3)+2T(m,4)]+m[T(n,3)+2T(n,4)]. Subtracting the incidence count and
adding these doubles once proves the formula.

The proof naturally gives an additive equality over natural numbers:
good + incidence = all + doubles. One must not subtract incidence from all
before adding doubles with truncated Nat subtraction.

## The signed recurrence and generating function

For square grids, 24a(n,n) simplifies to

```
n^8 - 6n^6 - 12n^5 + 35n^4 + 56n^3 - 150n^2
+ 16n [3 ∤ n] + 48n [n ≡ 2 mod 4] + (-12n^3+72n) [n odd].
```

The polynomial has degree 8. The odd-only correction is degree 3 times a
period-2 indicator, hence denominator (1-x)^4(1+x)^4. The other periodic
linear terms have denominators dividing (1-x^3)^2 or (1-x^4)^2.
The common denominator is exactly the proposed
D=(1-x)^9(1+x)^4(1+x²)^2(1+x+x²)^2.

The exact signed convolution coefficients of D are
```
[1,-3,1,3,-1,3,-8,0,2,2,10,-10,-2,-2,0,8,-3,1,-3,-1,3,-1]
```
Multiplying by the series, the coefficients of degrees 0 through 21 match
Barker's numerator (zero at degrees 0,1,21). For n≥22, fixing n mod12
reduces the convolution to a polynomial of degree at most8; nine evaluations
per residue prove that polynomial identically zero. The Python replay
checks these 108 exact identities, not an unbounded enumeration.
Lean also directly proves the signed recurrence by separating the polynomial,
period-2, period-3 and period-4 summands. The Lean theorem
GridGF.generating_function proves D*A=N directly in integer formal power series;
D has constant term 1, so this is the claimed rational generating function.

## Reproducibility and scope

All source definitions are explicit; no external mathematical hypotheses,
no sorry or native_decide in the verified proof modules. The separate
`source/check_formula.py` independently verifies the formula against direct
4-subset enumeration on 49 rectangles through 7×7 and the finite polynomial
certificate for the complete generating-function identity.

Local proof is not an accepted LTS submission; the correct target is not
registered on the current page. The existing review is the appropriate
place to provide evidence. The original statement's definitions are copied
faithfully at square dimensions, except for the intentionally corrected signed
integer recurrence.
