# Sylver Coinage: formalized infinite families of replies

Partial research toward [opening 16](https://lefttosolve.com/p/sylver-coinage-16).
This is **not** a solution of the full prize problem. The mathematics of
Hutchings' coprime-pair theorem and the Quiet End theorem is classical.
Our contribution here is a Lean formalization in the exact LTS Legal,
Win, Lose definitions, including a reusable unrestricted strategy
invariant. Credit for the statement definitions: @thatoneguy006. The
upstream pending split [PR #357648](https://github.com/lefttosolve2/open-math-agents/pull/357648)
separates odd and three even 2-adic cases; our opening16_odd proves its
odd-reply hypothesis in advance, but the split is not yet merged.

## Checked work

- win_transfer, lose_transfer: equality of generated additive
  submonoids preserves the exact game outcome.
- move_wellFounded, total, disjoint, win_iff_not_lose:
  arbitrary positions, including an infinite set of legal replies. The
  key is Mathlib's Noetherianity of the natural-number module, which
  yields a well-founded strict-supermonoid relation.
- closed_reply_strategy: any position invariant preserved by a legal
  two-move reply proves the position losing. It does not impose a finite
  cutoff on the first player's possible moves.
- ender_win: if a greatest safe gap is eliminated by every other safe
  legal move, the position is winning by a strategy-stealing argument.
- pair_complement, coprime_pair_win, opening16_odd: every odd
  reply n>=3 to opening 16 loses, uniformly; no enumeration.
- glued_symmetric, glued_win: the gluing form of the classical Quiet
  End theorem. If a symmetric semigroup with greatest gap F is scaled
  by d and adjoined a coprime n from its unscaled semigroup, the new
  greatest gap is dF+(d-1)n and symmetry is preserved. This formally
  disposes of infinitely many large coprime replies with one proof.
- scaled_two_generator_odd, reply40_odd: after {16,8u}, u odd>=3,
  every safe odd response leads to a winning position for the opponent.
  For n>=u use gluing; for n<u the even generator 8u is redundant after
  {16,n}. In particular not a single odd response answers 40.

## Sources and status

- [Sicherman, The Care and Feeding of Enders](https://sicherman.net/sylver/enders.html)
  for Hutchings and the Quiet End theorem.
- [Cilibrasi's campaign](https://github.com/rudi-cilibrasi/sylver-coinage)
  for current ordinary certificates, 38 answered by search and 40 still
  unanswered. Z and B28 are known P-nodes, not new discoveries here.
- Mathlib NumberTheory/FrobeniusNumber: existing exact Frobenius theorem,
  Bezout identities and Noetherianity.
- source/QuietEnd.lean includes the exact game definitions from the
  LTS statement (excluding the unsolved theorem) and only proved
  declarations. notes/axioms-all.log records kernel checks and standard
  axioms. No sorry, no native_decide, no extra axioms.

No final result claiming opening 16 wins or loses. Further even-reply
work requires separate strategy/coordinate reasoning.

## Exact additional reply-40 certificates and pruning

The 2026-12-28 scoped search used the existing public campaign cache (its
encoding is 1=P, 0=N, as verified in the upstream engine). The downloaded
cache prefix was incomplete and was used only to propose witnesses, never
as proof. An inverse index of minimal generators identifies a candidate
P-position that contains the starting semigroup and has precisely two
missing irreducible generators. Each generator is refuted by the other.
The index matched 271 published P nodes and 3,586 compatible search-cache
P nodes. Published P-position claims eliminate 16 even candidates to
reply 40 (see prune40.json), including the known nodes B28 and Z-prime;
they are not all independently formalized here.

- Candidate 26 is N: reply 11 reaches P={11,16,26,40}, replayed by the
  two published independent solvers, 3,740 states; alternative 19 also
  works, 95,133 states. These were prior search-cache outcomes, now
  independently replayed.
- Candidate 50 is N: reply 11 reaches P={11,16,40,50}. A new bounded
  search witness (no global priority claim); clean independent Python
  and sequential Kunz replays agree on P, Frobenius 85, exactly 7,432
  states, and Kunz memo verification passed.
- The direct odd replies to 40 are all refuted by the formal theorem.
  For the remaining even gcd-two symmetric candidates through 200,
  the Quiet End theorem and finite symmetric/ender pruning reduce
  2,455 exceptional odd obligations to 1,818 nonquiet ones, besides
  even obligations. A bounded genus-ordered witness hunt found 50;
  cross-root cache refinement checked 25 further roots with a cap of
  1.4 million exact states, no additional P witness. No unknown result
  is treated as a loss or a win.

The reusable comparable_move_win theorem generalizes strategy stealing:
if every safe reply remaining after a move would itself make the move
redundant, then the original position is winning. It too is kernel checked.

### Certificate compression and exact replay

For the three finite P witnesses above, the ordinary explicit game DAG
contains 85,470 states and 343,063 edges (1,691,651 raw bytes), independently
verified in 7.978 s. Keeping only P states and their reciprocal two-move
pairs plus theorem shortcuts reduces to 11,446 P states, 172,460 pairs
and 28,367 comparable-move theorem witnesses. Omitting the response
edges altogether and reconstructing them from the P masks yields a
**169,273-byte** compact JSON, a tenfold raw size reduction. Its independent
verifier proves every safe move is covered by either a reciprocal
two-move P witness or a checked comparable-move condition. No solver
or external cached result is needed for verification. Exact direct
residue closure plus memoization improved the same compact replay from
15.623 to 7.040 seconds. It recovered 176,605 reciprocal pairs and
28,367 comparable children. The compressed compact file is the final
certificate; the larger forms need not be stored.

To replay from this folder (standard-library Python only):
    python source/verify_compact_certificate.py certificates/reply26-50-compact.json

The repository also contains reproduction scripts; use gzip -d to expand
the archived certificate first. For an independent closure check, the
original all-multiples compact verifier is included.

Cross-root canonical gap-mask memoization on 20 identical finite positions
reduced 448,564 exact states to 271,404 (39.5% fewer), 6.24 to 4.40 seconds.
A cache-first move order reduced states to 225,425 but did not beat the
shared baseline wall time on this benchmark. Ender-with-explicit-witness
and comparable variants also did not improve this wall-time benchmark;
don't mistake an oracle or a smaller state count for a speedup.

## Auxiliary audit of published P-position {16,20,46}

This position is in Sicherman's list, not a new P claim. Its normalized
semigroup <8,10,23> is symmetric, F=45, so the infinite odd tail is
covered by the formally proved gluing result. All 16 exceptional odd
moves are covered (3 quiet enders, 13 exact native N rows; 403,383
memo states independently audited by the native verifier).
Of the 23 legal even moves, 18 have exact finite witnesses or edges to
cited published P-positions (and the reply to 2 is 3). Reciprocal edges
reuse the odd-child witnesses, e.g. 28 by 35. Moves 42, 50, 54, 70 and 90
remain open in this scoped audit. We do not claim the published P-position
has been fully recertified here, and we do not claim opening 16 is settled.

## Stopping point

The central unbounded even-reply question remains open. The scoped work
yielded exact formalized classical foundations, a bounded witness and
reusable certificate compression; the next finite search after those
improvements hit its budget without an answer to 40. No further repeated
brute-force search is justified without a new structural idea.

Discovery-input provenance: public prefix of
https://raw.githubusercontent.com/rudi-cilibrasi/sylver-coinage/main/sylver/move26_data/periodicity_x.cache
(7,363,008 bytes downloaded before a read timeout; SHA256
099f78186d368ee6540f03b14b405a92d7a3fea213d28e88ff0f16a4f55b5ddf).
The discovery script also reads the public
https://sicherman.net/sylver/ppos.html list. Neither is required for
the compact certificate verifier. To reproduce discovery, place these
in sylver/prior in the original working-directory layout and obtain
the campaign's solver.py and kunz_solver.cpp from its public source.
We deliberately do not republish the external cache or source tree.
The replay logs preserve the results of the independent solver checks.
