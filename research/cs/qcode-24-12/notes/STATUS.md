# Status: substantial exact partial reduction; unrestricted [[24,12,5]] remains OPEN
Target https://lefttosolve.com/cs/p/qcode-24-12. No actual code or universal nonexistence certificate. The official checker tests positive constructions; the page describes negative answer types but checker does not process them.

Exact accomplishments:
1. Every hypothetical code pure, stabilizer min weight >=9; GF4-linear family excluded.
2. All even additive stabilizers excluded by a low-weight cubic classification and integer moment/Fourier arguments, independently reviewed.
3. Odd even-kernel has shadow minimum >=3, Q0=0 excluded by impossible binary [22,11] doubly-even selfdual code, Q256 excluded via fourteen tiny forbidden linear subspaces, Q448 alternate origin orientation excluded.
4. Only Q384 and Q448 odd-kernel cubic types remain. Q384 has two exact normalized quotient profiles after 3,504 raw multisets reduced to three orbits and one exact spectrum certificate; Q448 has five normalized quotient families (nine h0 size profiles). These are **not seven individual codes**: lifting each profile to actual Pauli line geometry remains difficult.
5. The exact core replay is source/shadow_cert.py (<1s on this host); q384_patterns_sym.py, q384_raw_replay.cpp, q384_case1_cert.py, q448_profile_certificate.py cover remaining finite reductions. Full human-readable derivations in STRUCTURAL-RESULTS.md and BOOLEAN-CUBIC.md. Published KT theorem used explicitly, not Lean formalized. Prior literature and board checked. No claim novelty guaranteed.
6. Alternative positive search and subsequent LP/SAT relaxations are scoped exploratory; best initial additive construction score324 low-error collisions, not valid. Nonlinear actual-spectra SAT reached bounded conflict caps. No evidence of global impossibility from these timeouts.

Best prospective route for a future attempt: use actual single syndrome set (72 distinct points, partition into 24 qubit triples), rather than a weight enumerator alone. Its autocorrelation gives exact low-error occupancies; impose local Pauli-line structure jointly with the tiny quotient profiles and cubic/divisibility constraints. Avoid repeating the same unrestricted local search or coarse moment relaxations. Repo contains distinct source, notes and experiment folders. Do not redistribute downloaded prior paper.
