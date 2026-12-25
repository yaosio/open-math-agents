# Positional Nash equilibrium in deterministic multiplayer reachability games

LTS problem positional-nash-reachability-games. Research paused by owner at 20:54 UTC Dec 25, before a complete answer. Exact parent statement merged SHA530627738373edd72d3a8c8f696b2786bf1a3db7; both proof and finite counterexample (Lean-checked) allowed. No accepted proof in GitHub/wiki at the time. Formal statement models total directed edges, arbitrary target sets, fixed start, deterministic positional profile, and arbitrary history-dependent unilateral deviation. This matches the question, not the stronger equilibrium-from-all-starts variant.

## Literature and prior work
- Alluwaym/Main/Schewe MFCS2026, arXiv:2607.07151, conclusion: fixed-start pure positional NE, ENE and SPE for all-reachability games open; their result is randomized equilibrium.
- LTS board notes #3123761, #3138883: finite counterexamples to the stronger ENE/SPE conjecture exist, fixed-start counterpart remains unresolved. Successful earlier reductions include forceable-player elimination, coalition split, root unfolding and binarization. Earlier random and fixed-graph searches through 12 branching vertices yielded no fixed-start counterexample.

## New exact bounded synthesis
synth.py uses native SAT and counterexample-guided addition of universal profile constraints, simultaneously selecting arena, ownership and target labels instead of sampling target sets for a fixed graph. Each branching vertex has two action slots, labels on traversed edges are target players (equivalent to a nonbranching intermediate vertex), start is 0. Duplicate actions allowed; no targets initially acquired; vertex numbering can follow a rooted spanning tree, owner labels first-occurrence ordered, both action destinations ordered. Every player active; if a player lacks targets, adding arbitrary targets cannot remove any other player's profitable deviation. Trivial unreachable vertices can be discarded.
For any selected profile and witness player, SAT posits a closed orbit region avoiding that player's targets and an N-edge deviation walk with a target hit; these are exactly sufficient/necessary to exclude that profile as an NE. Independent BFS checker plus explicit alternative positional choices cross-checked 1,000 fixed instances, all matched.
A complete UNSAT result with only a subset of profiles is sound, as the added constraints are necessary for a counterexample. None/Python timeout is NOT UNSAT. Exact ordinary results, not kernel-checked:
- N=3,K=3: UNSAT .006s.
- N=4,K=3: UNSAT .259s (raw 10^4 sorted successor combinations × 3^4 owner assignments × 2^24 target labels before symmetry). N=4,K=4: UNSAT .114s.
- N=5,K=5: UNSAT 4.0s.
- N=5,K=3/4 and N=6,K=3: budget exhausted, no counterexample, NOT ruled out.
- Additional known structural cuts for K=3: no singleton can force its target (else fix winning player and use the two-player theorem); each complementary pair must force union of its targets (else opposing coalition safety strategies combine to no-winner equilibrium). Encoded with safety regions and finite ranking attractor. N4 K3 UNSAT .14s; N5/N6 K3 budget exhausted. No claim of novelty for these sound reductions; encoding is new to this research.

Run with Python 3.12 and python-sat: python synth.py N K cegis edge 200000 [cuts]. 'all' includes every profile at the start. python validate.py verifies the individual constraints independently. Logs preserved.
Claim attempt at 20:49 returned HTTP503 main_index_unavailable, no lease. No submission/note posted. Owner switched to Wolf3D native TrueType project; no new math compute.
