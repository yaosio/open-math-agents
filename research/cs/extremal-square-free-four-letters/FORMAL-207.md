# Formal finite lower bound: no counterexample shorter than 207

This is a fully checked local modular Lean proof of a partial result, not a proof of the entire LTS conjecture. The final theorem is `SadieShort207.short` in `PrefixBound207.lean`. The upstream theorem credited to @nlhoahiep (PR359333) excluded lengths below 105, using a prefix search and an exponential spacing lemma. We use the same soundness and spacing lemmas with B=8, period cutoff L=10 and K=6 distinct short-safe candidates; the bound is
`2^6 * (10+1-8) + 2*8 - 1 = 207`.

The archive `formal-207-modules.tar.gz` contains the exact checked source modules (Orig8Base; 76 independent chunks; Orig8Root), their logs, and corresponding SHA256 hashes. Every leaf reduction runs `decide +kernel`; no native computation/trust extension is used. The root combines the Boolean checks; the final theorem both connects the Boolean result to arbitrary words and uses the original left_end lemma. Root axiom audit: only propext. Final theorem: only propext, Classical.choice, Quot.sound.

## Reproduction

Use Lean 4.33.1 and the Mathlib revision pinned by LTS formal-conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, with the exact merged statement and R1 reduction for this problem. Obtain the accepted PR359333 proof body as `SquareFreeH2.lean`, removing only its final declaration named OMA.solution (to avoid a conflicting name). Place the compiled statement at OMAStatements/S_extremal_square_free_four_letters.olean, the compiled R1 at OMAReductions/R_extremal_square_free_four_letters_R1.olean and the compiled H2 research copy at SquareFreeH2.olean. Source for these is the public upstream repository at the indicated merged paths.

Extract the archive in this directory. In the pinned Mathlib Lean environment, run:

```sh
cd orig8mod
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -o Orig8Base.olean Orig8Base.lean
for f in Orig8Chunk*.lean; do lean -o "${f%.lean}.olean" "$f" || exit 1; done
lean -o Orig8Root.olean Orig8Root.lean
cd ..
export LEAN_PATH="$PWD:$PWD/orig8mod:$LEAN_PATH"
lean PrefixBound207.lean
```

The source computation is intentionally divided across modules to reduce kernel memory retention. This is not an LTS-submission-ready standalone finite proof under the single-file checker; the archive is for reproducibility. The independent ordinary 1303 bound remains stronger, and is not claimed Lean-checked.
