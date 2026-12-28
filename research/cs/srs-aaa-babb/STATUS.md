# Termination of aaa → ε, babb → abbba

Original open question: https://lefttosolve.com/p/srs-aaa-babb. Both proof and checked disproof eligible. The TPDB entry and official Lean statement agree. Prior board has extensive attempts; the accepted R1/R2/R3 reductions and R1.H2.R1 ordered cyclic trace cut are the basis, not new claims. No original solution yet.

## Global cubing reduction (Lean checked)
`lean/CubeLift.lean`: A separator for the crossing-trace transducer, conditioned on all letter counts divisible by 3, suffices for the unrestricted separator. The proof maps each word w to w³, which is neutral. Rotation of w³ follows by rotation of the corresponding split; a full block transduction on q lifts to a transduction on q³. Pure-2 words remain pure-2 after cubing. The theorem `full_iff_neutral` proves equivalence and `neutral_yields_both` proves the exact assumptions of R1.H2.R1.H1/H2 (using definitionally identical abbreviations). Local kernel check 3.85s, propext and Quot.sound only. This is a global reduction, not a finite length exclusion and not a proof of termination.

## Exact automaton invariant search
`source/dfa_cegis.py` synthesizes candidate deterministic regular separators from exact positive, negative and implicational examples. Seed and target checks, rotation closure and every rational transducer block transition 2^m b -> 0^a (b+1), with a+m ≡ b mod 3, are verified by finite product reachability, with no word length bound. An arbitrary run of extra triple zeros is represented by a finite state orbit. A successfully checked DFA would be a global regular-language certificate; no such DFA found yet.
* 2–20-state ordinary DFA syntheses UNSAT against accumulated necessary sample constraints, 21+ not resolved; solver claims only, no DRAT verification. No global regularity impossibility claim.
* Exact same 132 sample constraints, nine DFA states, same SAT engine: optimized BFS canonical state numbering and forced-distinct prefix states give 0.06179s and 334 conflicts; baseline 28.75861s and 427855 conflicts (wall 465×, conflicts 1281×), both UNSAT. See compare.log. These compare the identical invariant feasibility test, NOT the original termination problem.
* `nfa_cegis.py`: exact NFA-to-DFA determinization for all-word checking, sizes 3–7 UNSAT on necessary sample constraints. No certificate.
* `cyclic_graph_sat.py`: distinct sufficient certificate using arbitrary labeled graph, acyclic 2-edges and 000 loops, a function mapping each input block path to output path. Sizes 2–7 UNSAT; 8 and 9 UNKNOWN within conflict budget, stopped thereafter.
* `neutral_cegis.py`: conditions verification on all counts divisible by 3, exact product with three counter residues. Sizes 2–5 UNSAT; 6 UNSAT after lifting previous valid implications by taking cubes and sixth powers; 7 unresolved. Not an unrestricted impossibility result.
* Python requires python-sat (pip install python-sat if not already present). Scripts prefer existing /tmp/nash-pysat but use normal imports if installed. Logs preserve actual results.

## Next directions
Avoid blindly increasing automaton sizes; stronger conditional class using free class-two exponent-three group (729 states) may permit a simpler DFA, since all cubes map to identity and block transduction acts by the induced group endomorphism. More general repeatability constraints may be usable; this is speculative. Independent helper is working on a boundary-sensitive symbolic trace midpoint/reflection construction rather than automata. Original question remains open.
