# The 2-primary clone precision

This extends the odd-prime orbit proof in ODD-PRIME-CLONE-SUPERCONGRUENCE.md with separate sign bookkeeping.

Write C_a=C(k,2^a n) for the balanced signed coefficient and U_a for the unsigned number of balanced choices, with k>=2 and n positive even. For a>=1, the same independent cyclic rotations of 2-clone blocks and cyclic permutations of the 2^(a−1) block positions have the same bottom active-set rank estimates d>=2, d>=R/2, and d=R when only one original vertex is occupied.

For a>=2:
* If t=1, r=R>=2 and r−v_2(r)>=1, hence the orbit valuation bound is d+(a−1)−v_2(r)>=a.
* If t>=2, r/2−v_2(r)>=0 for every positive r (check r=1 and use 2^j>=2j for j>=1); hence d−sum v_2(r_i)>=0. The bound is >=t(a−1)>=2(a−1)>=a.
For a=1, d>=2 directly.

Thus every non-bottom-fixed orbit has size divisible by 2^max(a,2). Each bottom-fixed choice is an enlargement of a smaller balanced choice; it now always has positive sign because each expanded edge-choice has multiplicity four. Therefore

    U_a ≡ U_(a−1) (mod 2^max(a,2)),
    C_a ≡ U_(a−1) (mod 2^max(a,2)).

Moreover all negative choices at level a lie in nonfixed orbits, so U_a−C_a is divisible by 2^(max(a,2)+1). For a>=2 apply this estimate at level a−1 and compare the congruences, giving

    C_a ≡ C_(a−1) (mod 2^a).

For a=1, complementation of every endpoint choice preserves balance and the sign (the total edge count is even), pairs negative choices without fixed points, and hence U_0−C_0 is divisible by 4. This gives C_1≡C_0 mod4. Combining all cases yields C_a≡C_(a−1) mod 2^max(a,2).

As for odd primes, dividing by k! reduces the guaranteed normalized precision by v_2(k!). This is an ordinary congruence theorem, not a global nonvanishing result.
