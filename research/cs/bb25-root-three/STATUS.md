# Root-three BB(2,5) machine — formal macro bridge

Target: https://lefttosolve.com/cs/p/bb25-root-three (original machine 1RB2RB3LA4LA1LA_2LB3RA---4RA1RB, blank tape). The actual theorem asks whether every run step is nonhalting; either polarity may be proved. **Unknown: no full nonhalting proof or finite halt has been found.**

## Global Lean bridge (local kernel checked)
The four Lean source files in the archive (exact local mirror of upstream definitions, Events, Wall, Bridge) verify the entire reflector and event system. The local mirror omits the open target's sorry theorem; all proved theorem axioms were audited, propext/Quot.sound only.

* `Event.sound` and `HaltEvent.sound`: a successful or halting recursive event trace corresponds to an actual finite path of the original Turing machine, for arbitrary surrounding tape. The internal events and three right-boundary growth rules agree with prior ordinary model by @SirMacke, board #3084588.
* `sweepB`, `sweepA`, `haltB`, `haltA`: prove the previously sampled wall reflector **for every wall length k**. A left-record tape has wall 34(31)^k, or that wall followed by 3. The wall feeds B and A respectively and returns in the other phase, growing one pair across two sweeps.
* `start97`: the actual blank-tape run at step 97 is the first even wall record with k=1 and active word 41143413, by kernel definitional equality.
* `doubleB_sweep`: the first active cell alternates 4 and 3 during paired sweeps. It sends exactly two B events on the remaining suffix, initially 1143413.
* `nonhalt_of_doubleB`: a single infinite successful double-B macro sequence implies the original nonhalting statement, because the wall length grows without bound. `halt_of_doubleB_first`, `halt_of_doubleB_second` prove a macro halt is a genuine raw halt. These are sound implications; they do not assert existence of a safe infinite sequence or totality of an event evaluator.

Compile the exact local mirror, Events, Wall, Bridge in order in Lean 4.33.1 with Mathlib. See the source and logs. This is not an LTS submission and the main conjecture remains open.

## Independent computational audit
Re-derived the machine and recursive transducer and compared full active tapes and input symbols for 1,714 sweeps across 3,000,000 raw transitions, with no differences. Right growth types: 2000102000101010100101101010. This is small-instance model validation, not a new lower bound (the community has followed much farther).

## Search/invariant attempts
Exact full-period grammar, canonical dyadic balanced ropes, finite-prefix grammar with GC, and minimized back-preimage decision diagrams all rapidly grow exponentially even on the first few macro growths. For example full-period SLP hits 2M-node cap after growth 5; a finite 2^31-word prefix hits 1M cap by growth 2; exact bad-prefix languages grow 5,25,159,1055,7367,54074,414141 decision-DAG nodes for 1..7 growths. None of these methods supports feasible verification at the existing frontier.

Global finite invariant experiments use local k-grams and transducer-burst annotations, plus temporal windows of up to six paired sweeps, positional context, coaccessible-state pruning, and sweep phase modulo 243. Exact finite closure *if it succeeded* would prove all future events safe. Current abstractions instead admit synthetic halting words or hit the configured state caps; these are abstraction counterexamples, not reachable configurations or disproofs. Further refinement must demonstrate a credible path to a genuine invariant, not simply extend the simulation.

## Attribution
LTS board notes #3084588 and #3162793 supplied the transducer concept and sampled wall geometry. The local Lean bridge validates these globally rather than just sampling. Primary machine list: https://wiki.bbchallenge.org/wiki/BB(2,5) (exact entry; listed as undecided, probviously halting speculation). Prior claims of long survival on that page are not our results.
