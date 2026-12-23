# Quantitative complete fresh-prime towers (2026-12-23)

Let D(m)=m/gcd(m,sigma(m)), and let P be an arbitrary finite set of primes. Write n=prod_{p in P}p^{a_p} and t_P(k)=prod_{p in P}p^{v_p(k)} (the P-smooth part of k).

**Lean theorem `UniformOddTowerClass.uniform_class`**: there exist positive M,B and a coprime residue z modulo M and bound C, depending only on P, such that every prime q>C in that residue class is outside P, is -1 modulo each p in P, and for EVERY choice of a_p >=0 and EVERY odd b>=1, there is m>0 with

    D(m)=n q^b,   m <= B n q^b t_P(b+1) <= B n q^b(b+1).

The last inequality is the elementary divisibility t_P(b+1)|b+1. Thus the overhead relative to the denominator is independent of q and all old exponents, and grows at most linearly in b+1. The first inequality and all the residue-class/existence claims are kernel checked. Dirichlet's theorem gives infinitely many such primes, in a positive relative-density residue class.

Proof construction: K=(|P|+1)!. Select a finite squarefree prime menu F, disjoint from S=P union {2}, with every exact positive charge profile j_p in [1,K] represented (CRT/Dirichlet). Choose q=-1 mod each r in F and q=p-1 mod p^2 for each p in S, using CRT. For b odd, r|q+1|sigma(q^b). For each p in P, the baseline a_p+v_p(sigma(q^b)) is repaired by a shift j_p in [1,K] making the p-row quiet at P union {q}; the menu supplies one funded r realizing the whole profile. OneCarrierCore ensures exact denominator for q^b*r*prod p^(a_p+v_p(sigma(q^b))+j_p). For odd p, LTE gives v_p(sigma(q^b))=1+v_p(b+1); at p=2, q=1 mod4 gives v_2(sigma(q^b))=v_2(b+1). Bound B=(max F)*prod_{p in P}p^(K+1). This is a quantitative sharpening of the previous odd-length/positive-density donor results, not a claim to solve arbitrary q.

**Lean theorem `FullFreshPrimeTower.full_tower`**: if n is already attained by a fixed witness w, then increase C to max(C,w,sigma(w)) and B to max(B,w). The same coprime class then works for EVERY b>=0, with the same size bound. For even b, q=-1 mod every target p makes sigma(q^b) coprime to n (odd-length alternating geometric sum); q>w,sigma(w) makes w and q^b coprime and precludes cancellation at q. The exact coprime denominator projection gives D(w*q^b)=n*q^b. For odd b use the menu theorem. Taking the union of supports and maxima over finitely many base witnesses gives one common prime class for the complete towers above every member of any finite list of attained n.

No restriction on the old primes or their exponents; no assertion that n itself is attained absent a witness, and no assertion about fixed q outside the class. This is a controlled infinite family, not A162657 in full. All three modules were checked with the pinned Lean/Mathlib environment; axioms for their displayed theorems are precisely propext, Classical.choice, Quot.sound (no sorryAx). Dependencies are archived in the accompanying research repository.
