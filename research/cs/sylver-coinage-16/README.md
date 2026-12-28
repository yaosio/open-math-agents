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
