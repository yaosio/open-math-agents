# Exact reverse extension of a denominator witness
All algebra in this note is kernel-checked in PrimeLengthStripping.lean and DenominatorProjection.lean, pinned Lean 4.33.1/Mathlib, no extra axioms. This is not the unrestricted conjecture.

Let D(m)=m/gcd(m,sigma(m)); this equals the positive rational denominator in the original A162657 statement for m>0, as checked in main_denominator_eq.

**Exact projection.** For any positive coprime u,v,
D(uv) = [D(u)/gcd(D(u),sigma(v))] [D(v)/gcd(D(v),sigma(u))].
Indeed gcd splits over the coprime factors u,v; for each positive a, gcd(a,b*c)=gcd(a,b)*gcd(a/gcd(a,b),c). In particular if D(uv)=N and gcd(v,N)=1, then D(u)=N*d with d|sigma(v). This corrects the naive backwards extension: the newly exposed factor can include previously fully canceled helper primes, not just target primes.

**Exact reversible block extension at a fixed multiplier.** Fix n,k,V>0 with gcd(nk,V)=gcd(nk,sigma(V))=1. Then
D(nVk)=nV if and only if D(nk)=n, gcd(V,sigma(nk))=1 and gcd(V,sigma(V))=1.
The full new denominator V ensures no hidden cancellation on V. This includes a product of many fresh rows.

**Rough length.** For any base q and prime r, if r|G_q(L) with L>0, then L has a prime divisor <=r. To see it in the field F_r, the sum vanishes, hence q^L=1, q nonzero. If q=1 then r|L. Otherwise its multiplicative order divides both L and r-1 and exceeds 1. This proves prime-length isolation: when ell is prime, all prime factors of G_q(ell) are at least ell.

Consequently for q,ell prime, q not dividing n, k<q, k<ell, and ell larger than every prime factor of n, the implication
D(n*q^(ell-1)*k)=n*q^(ell-1) => D(n*k)=n
holds. No restriction on what other primes enter k except the numerical bound. If also q does not divide sigma(nk), the converse holds.

**Finite multiplier table stability.** For every fixed n and finite cutoff K, choose any prime ell>max(K,largest prime of n), and any prime q>K avoiding n and all sigma(nk) for k<=K. Then the complete set of multipliers 1<=k<=K realizing n*q^(ell-1) is identical to the set realizing n. Thus if n has a least witness multiplier, all sufficiently large fresh-prime/prime-length extensions preserve that least multiplier exactly; if n were missing, every such extension must have multiplier at least min(q,ell) when one exists. This is a precise backward-amplification route, not a claim that density-one alone proves n has a witness.

Exact independent replay: 8,183 coprime block projections and 59,660 prime-length multiplier equivalences.
