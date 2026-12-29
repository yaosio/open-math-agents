# Replaying the second-weight residual certificates

The preceding proof in `../../notes/SECOND-WEIGHT.md` reduces every second-weight support to these exact small residual structures. This is not an exhaustive search over unrestricted graphs or a solution to the root conjecture.

Dependencies: Python 3 with NumPy, C++17 compiler, gzip. Run in this directory:

```sh
gzip -dk n12-survivors.txt.gz n12-witnesses.txt.gz
sha256sum -c SHA256SUMS
python second_exact.py
python reps.py
g++ -O3 -std=c++17 two4n12.cpp -o two4n12
./two4n12 > n12-regenerated.txt 2> n12-regenerated.log
cmp n12-regenerated.txt n12-survivors.txt
python witness_replay.py
python n8_control.py
```

The 75,296 stored matrices are only necessary-moment survivors; every one has a checked opposite-sign signed-permutation automorphism. The two compressed files may be decompressed without running the enumeration to replay all exact witnesses. `root-replay.log`, `n12-root-regenerated.log`, `n8-root-replay.log`, `reps-root.log` show an independent rerun with matching results. C++ path strings were changed to working-directory-relative after the initial runs; logic unchanged; checksum manifest regenerated. `n12-survivors.txt` and `n12-witnesses.txt` hashes refer to their decompressed contents.
