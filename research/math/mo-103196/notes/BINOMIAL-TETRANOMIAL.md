# Complete classification of a binary binomial/tetranomial pair

Let f be a nonzero binary two-term polynomial and g a binary four-term
polynomial. Strip the monomial shift of f, so f=1+x^n for n≥1; individual
monomial shifts preserve all product weights. Then

**Theorem.** The pair fails the universal weight inequality (baseline 6)
if and only if

    g = x^e (1+x^n)(1+x^(kn)),     k≥2, e≥0.

This is a closed-form classification, valid for all exponent sizes and
including n=1. The minimum is exactly 4 in the exceptional case and
exactly 6 otherwise. No search is required.

## Proof

Both f and g have even weight and evaluate to zero at 1. Nonzero
products over F2[x] therefore both have positive even weight, at least 2.
The only possible combined weight below 6 is 4; both products must have
weight 2.

If fp=x^a+x^b (a<b), then reducing modulo 1+x^n shows n|(b−a),
so b−a=kn, k≥1. Cancellation gives

    p=x^a (1+x^n+...+x^((k−1)n)).

If k=1, p is a monomial and gp has four terms, impossible. For k≥2,
decompose g into its nonzero modulo-n residue components. Multiplying each
component by the geometric polynomial gives at least two distinct terms:
the extreme exponents add and their coefficients cannot cancel. Multiplication
cannot mix the residue classes, and the shift x^a merely permutes them.
Since gp has only two terms, g occupies exactly one residue class.

Let e be the least exponent of g, put t=x^n, and write g=x^e G(t) with
G(0)=1 and G of weight four. Strip x^(a+e) from gp and set
S_k(t)=1+t+...+t^(k−1). We have G S_k=1+t^L for some L>0.
Because G has even weight, (1+t) divides G: write G=(1+t)H.
Then H(1+t^k)=1+t^L. Reduction modulo 1+t^k forces k|L. Write L=ℓk
with ℓ≥1. Cancellation shows H=1+t^k+...+t^((ℓ−1)k).

Since k≥2, the exponents jk and jk+1 are all distinct. Therefore
wt(G)=2ℓ=4, forcing ℓ=2. Thus G=(1+t)(1+t^k), giving the exceptional form.

Conversely for that form choose p=S_k(x^n): fp=1+x^(kn) and
gp=x^e(1+x^(kn))²=x^e(1+x^(2kn)), each of weight two. Lower bound 4
follows from positive even weight. Outside the exceptional form no weight
4 is possible, hence all nonzero inputs have combined weight ≥6 and p=1
attains equality. ∎

## Independent audit

The proof was independently reviewed, including n=1, the normalization by
the least exponent, lack of cancellation, divisibility step, and converse.
The exact trellis algorithm agreed with the closed-form criterion on all
2310 small instances (n=1..7, all four-element supports in {0,..,10});
47 were exceptional. This test is a sanity check, not the proof.

For sorted exponents e0<e1<e2<e3 of g, the bad pattern is precisely
e1−e0=e3−e2=n, e2−e0 is a multiple of n at least 2n.
The characterization thus costs constant many integer arithmetic operations.

The original MathOverflow question gives some binomial/trinomial families
but not this classification. No novelty claim against the full literature
is made. This result is ordinary mathematics, not a Lean proof of these
polynomial statements.
