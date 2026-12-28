# Additional diagnostic attempts

These experiments do not prove or disprove the original machine.
- Finite boundary burst growth map F: tested all short input words through length 14, with memoized exact finite string transitions. No cycles or caps observed; the maximum visited word length was 18. This is not proof of totality for arbitrary finite bursts.
- Additive local-context ranking LP: one-step rank searches for context length 0–5 were reported infeasible by HiGHS. Multi-step searches for 2–3 growths with contexts 0–3 and 4 growths with contexts 0–1 were likewise reported infeasible. The 4-growth context-2 search was stopped at 149,009 graph states/443,406 constraints, no verdict. These are numerical diagnostics, not verified infeasibility certificates. A finite-burst ranking would only establish totality, not the infinite machine's nonhalting.
- The exact global reflector/event Lean bridge and the phase-independent period-count recurrence remain the principal verified results (separate archive and period directory). All tested invariant abstractions were unsuccessful, and there is no credible current full proof or compressed halting route.
