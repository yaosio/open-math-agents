# Tight projection cuts constrain the next comparison

An original budget b and cut with smaller-problem lower bound v and
constant mandatory charge c=v_original_extra satisfy v+c≤b in any
solvable state. If equality holds, no extra skipped comparison can
occur beyond the c distinct witnesses charged in ProjectionExtension.

If the next comparison uses two retained keys, under the fixed
prefix/suffix adversarial extension it is exactly the first comparison
of the projected tree. Both outcomes are possible when those keys were
incomparable, and each projected child must be solvable in ≤v−1.
A known child lower bound ≥v rules out that comparison.

If the next comparison touches a deleted key, its result is fixed under
the adversarial extension. A lower charged witness has smaller endpoint
in X and larger endpoint outside U; the dual upper witness has larger
endpoint in Y and smaller endpoint outside D. If the comparison cannot
be any such witness, it must be an additional skipped comparison, so
the projected budget is at most b−c−1<v. For a comparison between
incomparable deleted keys inside D or U, choose the fixed internal
extension to orient it as an ineligible comparison whenever possible.
Thus inside D both endpoints must be charged to avoid immediate
refutation, and similarly inside U. Between D and U it is always
ineligible. Between D and S or U and S it can discharge only the
corresponding deleted endpoint. This follows by the same distinctness
argument as the Lean projection theorem with one additional distinct
skipped query. It is an ordinary consequence; formal wrapper pending.

Intersect the allowed-move sets over all tight cuts. If empty, the
original state cannot fit its budget. This does not say that a surviving
comparison can actually lead to a solution.
