# Binary polynomial generator weight: exact characterization and a broad family

Source: [MathOverflow question 103196](https://mathoverflow.net/questions/103196)
and [Left to Solve transcription](https://lefttosolve.com/p/mo-103196).

**Scope:** complete ordinary mathematical answer to the binary case of the
original question, independently audited. The finite certificate is separately
replayed in Python; this is not a Lean proof of the entire characterization.
The actual LTS statement only formalizes the example of a bad pair already
given by the author. We do not submit that narrower claim as a full solution.

## 1. A finite characterization (all tuples, not just pairs)

Write each generator as (g_j(x)=\sum_{i=0}^{d} g_{ji}x^i), with binary
coefficients, where d is the maximum degree, taking d=0 if all are zero.
For any nonzero input polynomial p, remove its initial monomial shift,
which preserves all output weights. Its first coefficient is then 1.

Process coefficients in increasing order, appending d zero coefficients at
the end. A state s in {0,1}^d stores the previous d input bits, most recent
first. On reading u in {0,1}, form x=(u,s_0,...,s_{d-1}), move to the first d
bits of x, and charge the number of generators for which
\(\sum_i g_{ji} x_i\) is 1 modulo two.

Polynomial multiplication is convolution, so the sum of these charges
is exactly the sum of the Hamming weights of the generator products.
The initial and terminal states are both zero. Conversely any finite walk
starting at zero with first label 1 and ending at zero encodes a nonzero
polynomial, and produces its exact output weight (the final d bits are
zero, except when d=0).

Let c be the charge for the initial transition with input 1, and s1 its
destination. Let D(s) be the shortest weighted path distance from s to zero.
All states reach zero by d zero inputs. Hence the exact minimum is

    d_free = c + D(s1).

That includes catastrophic encoders, zero-weight edges, and zero generators;
we optimize over finite nonzero input polynomials, not infinite sequences.
Dijkstra on the reversed graph computes D using 2^d states, 2^(d+1) edges,
and O(d 2^d) operations for a fixed generator count, with space O(2^d).
The pair (or tuple) has the requested property if and only if this value
equals the sum of the generator weights (which is attained at p=1).

Since edge weights are nonnegative, a shortest path can erase repeated
states. There is a minimizing input of degree at most 2^d−1 (including the
d=0 case). This is a finite characterization of all binary polynomial tuples,
not a test for only short inputs chosen arbitrarily.

**Exact certificate:** a potential D with D(0)=0 and D(s) ≤ w(s,u)+D(t)
for every transition s→t proves the lower bound c+D(s1) by telescoping.
A polynomial p achieving that weight gives the matching upper bound. The
replayer checks each edge using coefficient lists and independently
multiplies the witness polynomial.

The underlying trellis/free-distance method is standard in convolutional
coding; for context see [MIT 6.02 Viterbi notes](https://www.cs.princeton.edu/courses/archive/spring18/cos463/papers/6.02-chap8.pdf).
No priority claim is made for the standard characterization.

## 2. An exact structural compression

Independent monomial shifts of each generator preserve each output weight.
Strip them first. Let h be the gcd of all remaining support exponents; use
h=1 if the gcd is zero. Write the normalized generators as G_j(x^h).
Every input has a unique polyphase decomposition

    p(x) = Σ_{r=0}^{h−1} x^r p_r(x^h).

The products G_j(x^h) p(x) separate into disjoint residue classes, and their
total weight is Σ_r Σ_j wt(G_j p_r). Each nonzero phase contributes at least
the core minimum. Conversely a core minimizing input, dilated by h, attains
that minimum. Thus the exact free distance of the original tuple equals the
core free distance. The property and generator weights are preserved too.

Example: dilate the GSM generators by 1000 and independently shift them by
0, 12, and 37. Their largest degree becomes 6037. The naive trellis would
have 2^6037 states, while the compressed trellis has 2^6=64 states and gives
the same exact minimum 14. This is a state-count reduction, not a claimed
timing benchmark.

## 3. An infinite family beyond the examples given in the question

**Theorem.** Let n≥2 and f=1+x^n. Let g be any binary polynomial with exactly
four nonzero coefficients, whose support meets at least two distinct
residue classes modulo n. Then for every nonzero binary polynomial p,

    wt(fp)+wt(gp) ≥ 6 = wt(f)+wt(g).

In particular g=1+x+x²+x^n works for every n≥3, and g=1+x+x^n+x^(n+1) works for every n≥2, and all independent shifts
and simultaneous dilations work as well. There is no restriction on the
highest exponent of g apart from the four distinct terms and residue condition.

**Proof.** Both f and g evaluate to zero at x=1. The nonzero products fp and
gp have positive even weight, at least 2. If their combined weight is
less than 6, each must have exactly two terms. Write fp=x^a+x^b (a<b).
Modulo 1+x^n, the remainder is x^(a mod n)+x^(b mod n), so the residues
agree and b−a=kn for k≥1. Cancellation in the polynomial domain gives

    p=x^a(1+x^n+...+x^((k−1)n)).

If k=1, p is a monomial, so gp already has weight four. If k≥2,
decompose g into its modulo-n residue components. Multiplication of each
nonzero component by the nonmonomial geometric sum has at least two terms:
the lowest and highest exponents of a product are respectively the sums of
the lowest and highest exponents of the factors, with nonzero coefficients.
These components remain in distinct residue classes, and the monomial shift
only permutes classes. At least two components therefore contribute at least
four terms to gp. This contradicts the alleged weight two. Equality is attained
by p=1. ∎

Independent audit confirmed the proof, and separately computed GSM distance
14 via a forward dynamic-programming calculation as well as the Dijkstra
potential replay. This family is broader than the explicit binomial/trinomial
examples in the question; no literature novelty beyond that is claimed.

## 4. Concrete results and replay

- GSM generators octal 133, 171, 145 = decimal 91, 121, 101:
  minimum weight 14, attained at p=1. All 128 transition inequalities replayed.
- Original question's known pair 5,7: exact minimum 5.
- Example bad pair N=6 (79,95): minimum 7, attained at p=19;
  the author's p=x+1 has combined weight 8, still less than baseline 11.
  For every N≥6, direct cancellation gives fp=x^(N+1)+x^N+x^4+1 and
  gp=x^(N+1)+x^N+x^5+1, so the combined weight is 8<11.

From this folder:

    python source/free_distance.py
    python source/verify_certificate.py certificates/examples.json
    python source/compress.py

The certificates verify the exact lower and upper bounds without enumerating
polynomials of unbounded degree.

## 5. LTS statement mismatch

The actual declaration OMA.S_mo_103196.main in
[statements/mo-103196.lean](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-103196.lean)
only proves that the explicitly provided bad-pair example fails for p=x+1
and N≥6. That claim is correct but does not characterize good pairs or
construct a new family. A faithful replacement could state the finite
degree test for all generator pairs over ZMod 2 (equivalence of the
universal inequality with testing all nonzero p of degree ≤2^d−1), and/or
the binomial/four-term residue family theorem above. No weaker submission
or lease requested.

## 6. Kernel-checked reusable trellis certificate

[source/TrellisPotential.lean](source/TrellisPotential.lean) proves by induction a potential lower bound for every finite path in an arbitrary weighted deterministic transition system, with no length cutoff. The 64-state GSM instantiation checks every edge inequality by ordinary `decide`; it certifies weight ≥14 for every terminated input beginning with 1 and attains 14 on the input 1 followed by six zeros. Lean 4.33.1 passes the proof and axiom audit in 10.458 seconds. The generic lemma uses only `propext`; GSM lower and achieved use standard axioms only. See [log](notes/lean-check.log). The correspondence between binary polynomials and these paths is the ordinary proof above, not a separate Lean proof about Mathlib.Polynomial.

## 7. Complete closed-form binomial/tetranomial classification

[Main classification proof](notes/BINOMIAL-TETRANOMIAL.md): for f=x^a(1+x^n), n≥1, and any four-term g, the exact minimum is 4 if and only if g=x^e(1+x^n)(1+x^(kn)) for k≥2; otherwise it is 6. Independently audited; all 2310 small test cases agreed with the exact trellis, including 47 exceptions. The classification itself is an ordinary proof and needs no search. Run `python source/check_classification.py` for the sanity test.

## 8. The classification is now formally verified

[BinaryWeight.lean](source/BinaryWeight.lean) proves the full binomial/tetranomial classification in Mathlib polynomials over ZMod 2. In particular `BinaryWeight.shifted_binomial_tetranomial_good_iff` gives both directions for an arbitrary positive binomial gap, arbitrary monomial shift, and every polynomial of support cardinality four. `BinaryWeight.binomial_tetranomial_bad_iff` gives the equivalent counterexample condition; an explicit geometric-sum witness attains weight two in each product. Additional general checked lemmas cover evaluation parity, binomial divisibility, geometric quotients, and monomial shift/expansion weight preservation. Lean 4.33.1 checked the exact source and seven axiom reports in 6.470 seconds; only propext, Classical.choice, Quot.sound. [Verification log](notes/binary-weight-check.log). This is a stronger formal result than the LTS statement's given single counterexample; still no weaker LTS submission.
