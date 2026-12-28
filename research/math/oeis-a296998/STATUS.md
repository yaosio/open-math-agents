# Verification status (2026-12-28)

**Complete local theorem**: exact count of all four-point placements with no
axis-aligned three-term AP, for arbitrary finite rectangular grids.
**Complete local theorem**: the original, signed square-grid recurrence.
**Complete local theorem**: the conjectured generating function as an equality
of formal power series over integers, after multiplying by its unit
denominator.

Lean 4.33.1, Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474.
All 14 modules pass; `GridResult.rectangle_count`, `GridResult.square_scaled`,
`GridResult.correct_recurrence`, `GridResult.signed_main`, and
`GridGF.generating_function` report only propext, Classical.choice, Quot.sound.
The counting proof uses exact finite bijections and incidence double counting;
no brute force over arbitrary grid placements. The Python companion independently
checks finite controls and a polynomial-identity proof of every coefficient.

The original LTS statement is flagged as mis-stated (natural subtraction).
Review #121489 is open. Earlier contributor @chalu72 proved the square
signed recurrence by the same mathematical method (comment 7269793895);
no duplicate solution PR. This archive adds the rectangular count and formal
power-series identity, without claiming priority or official acceptance.
