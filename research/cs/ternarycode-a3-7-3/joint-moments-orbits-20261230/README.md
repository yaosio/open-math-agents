# Joint histogram and global orbit constraints
No global 100-word solution yet. The two older exact SAT core exclusions
>=66/60 were retracted due to raw inputs to a unary totalizer; see correction
checkpoint. Only the direct >=72 invariant core exclusion is safe until
corrected replay finishes. The safe global masters therefore cap intact
core at 69. This bound applies to any code, since a larger intact core
would extend to a size100 code excluded by the direct enumeration.

New independent exact constraints for arbitrary size100 codes:
- 216 orbit groups give 5724 nontrivial pair capacities.
- 43,272 triples having all three pair bounds nontrivial were checked by
  exact conflict MIS recurrence, 40,797 improve the bound implied by the
  three pair constraints and individual capacities. The selected 4,941
  cap<=6 with improvement>=3 encoded through 720 shared pair counters.
  No symmetry is required. Four known99 seeds obey the pair/triple bounds.
- Strong triple and pair appender adds 17,579 variables and ~140,254
  clauses including safe intact-core bound. Appenders require explicit
  fullcap>=69 pending corrected smaller-core proof.
- Unconditional radial profiles: 40 joint directions of form ±E_i±E_j
  per global and low branch. Exact dual replay over all 205,216 retained
  profiles, checked integer overflow safety. 27 global and 10 low branch
  cuts selected by LP redundancy heuristic; valid regardless of heuristic.
  E5+E6<=2638 is one example. Every selected cut's exact integer rounded
  value and source dual identified in JSON.
- Build safe masters with append_hierarchical_moments_joint.py and
  append_order12_orbit_triple_caps.py (arguments copies 1, core cap 69,
  triple atlas). Older non-safe masters with 57/63 marked RETRACTED.
- Independent helper audit: corrected residual pool exact threshold counts,
  greedy clique count partitions, lex-leader, pair/triple constraints,
  canonical prefix and pool symmetry search valid. All current
  exact_groups call sites audited; only original hardpool raw-list misuse
  found. Global puncture master constructs genuine threshold vectors.
- Corrected residual SAT replay underway. Earlier DRAT on faulty formula
  is NOT proof of intended problem. No new negative claim without cap0
  and verified corrected proof. 
