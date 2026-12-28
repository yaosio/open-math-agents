# Unified table soundness and work-in-progress range proof
The generic FamilyShape and UnifiedCertificate lemmas pass Lean 4.33.1
with standard axioms. The global induction establishes all dense and
sparse claims based on strictly smaller values. UnifiedRows.row_sound
and UnifiedRows.all_valid have also passed within UnifiedConcreteSample
(see latest local logs). The ordinary independent replay verifies all
27,648 dense and 2,411 sparse slots and 28,997 remaining nonpacked splits
in 0.113 s. This is in addition to the already kernel-verified 1,242
packed comparisons and generic coverage proof. The compact packed
example dropped from 256,706 to 165,255 source bytes and passed in 58.276 s.

UnifiedConcreteFull.WIP.lean.gz is a generated candidate conditional on
the modulus-243 periodic envelope. It was 473,815 bytes before further
fixes, including the local mirror. It is not a verified final proof.
The envelope itself remains to be kernel-certified. The modulus-81
ordinary alternative is exact but its unprepared Lean proof hit
memory/time limits. Do not describe the target range as completed.
