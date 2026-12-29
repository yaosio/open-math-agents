#!/bin/bash
set -euo pipefail
# From the research directory:
python source/variant_groups.py /tmp/pgl9-
for f in orbits anchor_check special_cover generic_cover pool_cover exact_pool pair_cover; do
  g++ -O3 -std=c++20 source/$f.cpp -o /tmp/pgl9-$f
done
/tmp/pgl9-orbits /tmp/pgl9-psl.txt /tmp/pgl9-psl-reps.txt /tmp/pgl9-psl-ids.bin
python source/verify.py obstruction
/tmp/pgl9-special_cover /tmp/pgl9-psl.txt /tmp/pgl9-psl-reps.txt /tmp/pgl9-psl-ids.bin certificates/psl-high-reserved.txt /tmp/psl-special-blocks.txt 123 0
python source/verify.py /tmp/psl-special-blocks.txt partial
python source/verify.py certificates/psl-best-partial.txt partial
# Repack a verified near-complete certificate with 54 generic orbit IDs.
# The final solver uses the supplied partial certificate directly rather than replaying heuristic timing.
/tmp/pgl9-exact_pool /tmp/pgl9-psl.txt /tmp/pgl9-psl-reps.txt /tmp/pgl9-psl-ids.bin certificates/psl-best-partial.txt /tmp/psl-repacked.txt 55 180 54
