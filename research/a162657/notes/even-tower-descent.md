# Exact even-tower descent and an obstruction to bounded repair

Let D(m)=m/gcd(m,sigma(m)). Given a bound C, fix a prime q>C with q=-1 mod every prime p<=C, and with q>max{sigma(u):1<=u<=C}; such primes exist by CRT/Dirichlet. For every even b>=0 and every n>0, the following are equivalent:

  (i) some m>0 with m<=C*q^b has D(m)=n*q^b;
  (ii) some u>0 with u<=C has D(u)=n.

This is `EvenTowerDescent.bounded_equiv`, Lean checked including both directions (no sorryAx). It complements the quantitative odd tower construction: the same bounded cofactor strategy cannot create a missing denominator on all even towers. In particular, for a hypothetical missing n, every witness for n*q^2 in such a prime class must have m/q^2>C; the limit along more and more restrictive classes is infinite (interpreting nonattainment as infinite). For an attained n with smallest witness w, the ratio of the minimum witness size for n*q^2 to q^2 is exactly w whenever q is chosen as above with C=w. The claim extends simultaneously to all even b. This is a real restriction on proof design, not a conjectured global obstruction.

Proof: q^b|m so m=u*q^b with u<=C, q coprime to u. Every prime p|u satisfies q=-1 mod p, and sigma(q^b) is an odd-length geometric sum hence 1 mod p. Thus gcd(u,sigma(q^b))=1. Exact denominator projection yields D(m)=D(u)*q^b/g with g=gcd(q^b,sigma(u)); from the claimed denominator D(u)=n*g. Since g divides both q^b and D(u)|u, g=1. Conversely u with D(u)=n is coprime to q^b, sigma(q^b) is coprime to u, and q>sigma(u), so the two cross cancellations vanish. Exact equality follows. The condition q>sigma(u) is only necessary as a hypothesis on the converse, not on descent.

This generalizes the previous prime-length stripping barrier to an entire even-exponent family at a fixed prime class, including the fixed exponent 2. No computation or unverified external assumptions. It identifies a useful test: an unconditional uniform bounded construction for even q-towers with arbitrarily restrictive negative classes would immediately prove the original conjecture, whereas enlarging a fixed bounded menu will not automatically do so.
