#!/bin/bash
set -euo pipefail
# Run from research/math/perfect-partition-derangements-reduced-latin-squares-every-n.
python source/variant_groups.py /tmp/pgl9-
for f in orbits generic_cover_cut pool_cover_cut exact_pool_anchored; do
    g++ -O3 -std=c++20 source/$f.cpp -o /tmp/pgl9-$f
done
/tmp/pgl9-orbits /tmp/pgl9-pgl.txt /tmp/pgl9-pgl-reps.txt /tmp/pgl9-pgl-ids.bin
python source/verify.py certificates/pgl-special-balanced.txt partial pgl
python source/projective_invariant.py /tmp/pgl9-pgl-reps.txt /tmp/pgl9-pgl-ids.bin certificates/pgl-special-balanced.txt
/tmp/pgl9-generic_cover_cut /tmp/pgl9-pgl-reps.txt /tmp/pgl9-pgl-ids.bin certificates/pgl-special-balanced.txt /tmp/pgl-replay-generic.txt 19 100 108 || test "$?" = 3
/tmp/pgl9-pool_cover_cut /tmp/pgl9-pgl.txt /tmp/pgl9-pgl-reps.txt /tmp/pgl9-pgl-ids.bin /tmp/pgl-replay-generic.txt /tmp/pgl-replay-pool.txt 25 120 27 || test "$?" = 3
/tmp/pgl9-exact_pool_anchored /tmp/pgl9-pgl.txt /tmp/pgl9-pgl-reps.txt /tmp/pgl9-pgl-ids.bin /tmp/pgl-replay-pool.txt /tmp/pgl-replay-full.txt 77 120 27
python source/verify.py /tmp/pgl-replay-full.txt pgl
python source/verify.py certificates/pgl-order10-complete.txt pgl
