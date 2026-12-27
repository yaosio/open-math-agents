# Exact Fourier-moment filter for weighted quotient profiles

Let A be a putative 50-point difference basis of F2^10, decomposed into fibers A_i over a 4-dimensional quotient (kernel F2^6), with a_i=|A_i|. For a nontrivial kernel character chi, set f_i = sum_{x in A_i} chi(x), an integer with |f_i| <= a_i and f_i = a_i mod 2.

The total cross-pair capacity for quotient difference d != 0 is c_d = sum_{i<j, i+j=d} a_i a_j. Coverage means that its 64 convolution counts all exceed or equal one. Thus their nontrivial character coefficient satisfies

    |sum_{i<j,i+j=d} f_i f_j| <= c_d - 64.

The within-fiber pair capacity c_0 = sum_i binom(a_i,2). Its 63 nonzero convolution counts likewise exceed or equal one. Diagonal terms contribute exactly 50, so

    48 - 2(c_0-63) <= sum_i f_i^2 <= 48 + 2(c_0-63).

The signed integer vector list is enumerated exactly, using only partial-assignment triangle bounds and sum-square bounds; global sign symmetry removes one half. Keep the distinct square vectors v=(f_i^2). Every one of the 63 nontrivial kernel characters must produce a listed vector. Let its multiplicity be lambda_v >=0. Parseval imposes

    sum lambda_v = 63,
    sum lambda_v v_i = 64 a_i - a_i^2.

Fourth moments give

    sum lambda_v v_i^2 >= 64(3 a_i^2 - 2 a_i) - a_i^4,

since the ordered additive quadruple count includes all three pairings of equal entries, with overlap counted correctly. For even a_i, the number of nontrivial characters with f_i^2 not congruent to a_i^2 mod16 is either zero or 32: the parity of the number of negative evaluations equals chi applied to the XOR of the fiber. In particular that count is <=32.

These are linear necessary constraints on lambda; infeasibility is certified by an exact integer Farkas vector. The floating-point solver is only used to propose the vector, which is then verified with arbitrary precision integer dot products against every enumerated square vector and right-hand side. The constant-coordinate correction handles rounding without relying on a solver tolerance. No conclusion on feasibility is drawn from a failure to find a contradiction.

Replay:

    python export_profile_cases.py
    g++ -O3 -std=c++17 profile_dfs.cpp -o profile_dfs
    g++ -O3 -std=c++17 profile_walsh.cpp -o profile_walsh
    for f in profilecases/{9,10}-*.txt; do ./profile_dfs "$f"; ./profile_walsh "$f"; done
    python profile_walsh_moments.py 9 10

Results are scope-limited capacity-profile exclusions; they are NOT a global result on 50-point difference bases. Large generated candidate lists may be regenerated rather than committed.
