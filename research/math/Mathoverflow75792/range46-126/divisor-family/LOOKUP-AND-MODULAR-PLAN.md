# Lookup refinement and modulus proof plan
All ten identical sample blocks passed with the balanced tree of packed
authoritative keys. Reported cumulative type-check times: array 68.8 s,
pattern-match 75.7 s, balanced tree 51.8 s. Wall times 163.8, 171.1, 133.9 s;
machine load differed so this is provisional, not a controlled benchmark.
The old array benchmark had an unrelated dimValid decidability error, so
only its ten numeric block checks are compared. Tree solo has no errors.
The ordinary full certificate was still too slow/memory-heavy; plain array
run stopped after sp24 with numerical checks so far valid. Tree full source
is under 512 KiB after replacing local mirror by exact import; unverified.

FastDecode.evalAt_eq and UnifiedRows.familyValidFast_eq are kernel-verified,
standard axioms. Directly carry suffix extent and compute number and weight
in one pass, and use shift-based residual extraction.

The two reduction drafts are planning artifacts, not submitted, not eligible
until the already filed parent reduction merges. The first local fixed
main passed; the second is being checked. They separate a universal
modulus-243 envelope from a conditional range certificate, then split the
finite closure into four genuinely smaller cost ranges. They use only
hypotheses H1..H4 and lemmas, no extra definitions. Mod243 numerical cost
chunk 29..32 passed all ten arithmetic checks; generic wrapper correction
and complete kernel replay still pending. No claim of formal envelope or
range completion.
