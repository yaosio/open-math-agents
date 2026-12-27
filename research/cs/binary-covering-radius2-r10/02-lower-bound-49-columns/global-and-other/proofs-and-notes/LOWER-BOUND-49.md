# Lower bound l₂(10,2) >= 49 (ordinary exact computation)

A binary radius-two covering code described by r=10 and k columns is equivalent (after adjoining zero and translating) to a difference basis of k+1 points in F2^10. We have ruled out k<=47 in LOWER-BOUND-48.md, and now exclude k=48 (A49) as follows.

1. Existing 16/33 and 17/32 cut exclusions, independently checked earlier (A49-REMAINING.md and independent-A49-16split-audit.md, agent-A49-near-tiling.md), give global nontrivial Walsh magnitude at most13.
2. Entire 18/31 cut exclusion (a49-18-full-closure.md): affine-four-flat bound6; every 18-side is Sidon; forced 6-circuit; exact 19 quotient shapes→one, four exact-cover cell XOR equations contradict Sidon. Hence global cap11.
3. Entire 19/30 cut exclusion (a49-19-full-closure.md): small side contains a six-point affine circuit. 32-cell quotient counts with at most3 doubled labels, complete marked GL4 and GL5 classifications, compatible marginal spectra, one-bit signed lift and four-bit exact simultaneous lift. All remaining108 marked pairs excluded, no search caps. Hence global cap9.
4. Previously independently checked global cap9 impossibility (agent-A49-cap9-radical.md and agent_a49_cap9_replay.py).
5. Therefore A49 impossible. Known positive 50-column construction remains valid, hence 49<=l₂(10,2)<=50. This does not assert an exact optimum or a valid 49-column construction.

This is an ordinary exact/computational lower bound, not Lean or LTS acceptance. All sources and reproducible algorithms preserved. Actual LTS checker is positive-construction-only and cannot be supplied a false witness. A lower-bound research note may be published through the authorized permitted route with independent audit now confirming the final 108 case accounting.

**Independent catalogue audit:** The 18/31 multiplicity-two step originally relied on a downloaded catalogue that omitted some projective codes. We replaced it with a complete 36,288,252-normalization orbit enumeration (241 classes), exactly matched the 27 previously excluded survivors, and independently excluded the sole extra survivor. See [A49-INDEPENDENT-PROJECTIVE-CLASSIFICATION-REPAIR.md](A49-INDEPENDENT-PROJECTIVE-CLASSIFICATION-REPAIR.md). This removes that external catalogue assumption and preserves the lower bound.
