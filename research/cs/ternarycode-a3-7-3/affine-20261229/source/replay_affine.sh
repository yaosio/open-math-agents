#!/bin/sh
set -eu
CADICAL=${CADICAL:-cadical}; DRAT_TRIM=${DRAT_TRIM:-drat-trim}
python source/parity_hyperplane_bound.py
python source/affine_one_outlier.py
python source/affine_two_outliers_exact.py
python source/verify_affine_two_outliers.py
python source/zerosum5_10_codes.py
python source/verify_zerosum5_10_codes.py
python source/affine_three_outliers.py > /tmp/a373-affine-three-outliers.log
python source/verify_affine_three_outliers.py
python source/two_optimal_zero33.py
python source/verify_two_optimal_zero33.py
for c in 1 2; do
 python source/two_zero33_sat.py "$c"
 status=0; "$CADICAL" -q "/tmp/a373-two33-$c.cnf" "/tmp/a373-two33-$c.drat" || status=$?
 test "$status" = 20
 "$DRAT_TRIM" "/tmp/a373-two33-$c.cnf" "/tmp/a373-two33-$c.drat" > "/tmp/a373-two33-$c.verify" 2>&1
 tr '\r' '\n' < "/tmp/a373-two33-$c.verify" | grep '^s VERIFIED'
done
python source/affine_four_outlier_profiles.py
python source/verify_four_outlier_profiles.py
python source/affine_four_outliers_exact.py > /tmp/a373-affine-four-outliers.log
python source/verify_affine_four_outliers.py
