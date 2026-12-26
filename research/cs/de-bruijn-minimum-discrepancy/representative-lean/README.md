# Representative-level Lean certificate progress

These are checked proof infrastructure and partially reflected numeric
certificates for order nine over five letters. **The final order-nine existence
theorem is not yet checked.** We now avoid unfolding the 1,953,125 states.

- FiveCanonical.key_iff: two states have equal canonical circular-difference
  necklace key iff in the same increment-register orbit.
- FiveWordCode and FiveFastDecode: exact base-digit encode/decode and ternary
  representative coverage. FiveFastKey and FiveRawKey: arithmetic rotation
  and raw-code key computation equivalent to canonical key. On the same 128
  key rows the initial Lean proof run took 40.053s, arithmetic rotation
  12.224s, and direct raw-code arithmetic 8.440s. These are wall-time
  measurements on the same setup, not separately controlled CPU trials.
- NumberedTerminalJoin.numbered_terminal: all parts have initial cycles,
  and each numbered part has a compatible contact with a lower-ranked part.
  Therefore independent per-row checks certify all joins; no intermediate
  permutations have to be computed. GenericOrbitEdits proves checking each
  coordinate edit of a representative covers the whole orbit.
- FiveOrbitCertificate.assemble: fully verified reduction from abstract
  core data, ordinary row safety/keys/ranks, direct coverage, boundary and
  parent witnesses to the generic terminal invariant. FiveTableChoice
  avoids checking an executable hash table; sorted unique row keys allow
  a classical lookup, and direct supplied witness indices prove membership.
- FiveNumericChecks.freeCode_sound certifies free profiles using one
  present-letter witness or two ordered indices per letter, rather than
  searching; safeFive proves the singleton/pair interval test is sufficient.
- FiveNumericRegister proves the raw integer append and increment-register
  formulas. FiveCoreRows/FiveCoreCycles supply a small explicit core
  permutation and per-cycle common-root witness proof.

Verified numeric data for the actual pruned order-nine certificate:
* All 19,683 ternary representatives map to one of the 15,038 ordinary
  keys or 13 core orbit keys, reflected in Lean by
  OrbitWitness9.allCoverage, all five independently checked proof modules.
* All 15,038 ordinary row keys, sortedness, ranks, inverse rank indices,
  uniform pure exclusion and star witness checks are kernel-verified
  in OrbitRows9.allRow and allRank. Explicit nonstar rows still require
  the separate phase-safety checks.
* All 585 explicit core entries passed the numeric checks for injective
  sorted codes, next/prev inverse, register stability lookup, rank,
  safe histogram, buffer recurrence and cycle-root reach witness, and
  the 13 core key checks. OrbitCore9.allCore/allKeys standard axioms.
* OrbitRows9Sound reifies the row-key/sortedness/rank/star/uniform results
  and proves ternary coverage once the actual core key membership is
  supplied. All source declarations checked using standard axioms only.
* Pending: reflect numeric core data into CoreRows and its rank cycles;
  parent and boundary witnesses and explicit nonstar safety; then use
  FiveOrbitCertificate.assemble and the conditional assembly theorem to
  obtain actual order-nine existence. Numeric parent/boundary generator
  is included but not yet fully checked.

Archive Orbit9-verified-data-and-logs.tgz contains the data source modules,
proof modules and verification logs; SHA256
b3f4bec69bbf42d9f15fcc420b8e645731b447bbd9bc0f9b393f8fccc0c877ce.
Every source file is under 512KiB. The larger data files have been packed
with a tree of fixed-width integer chunks. This is a local modular
certificate, not an accepted LTS submission. All proof checks use
standard Lean axioms (no native_decide). Do not mistake the partial
numeric checks for the final theorem.
