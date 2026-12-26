# Missing five-letter small orders filled

The order-3 through order-9 five-letter instances were previously
kernel checked in local modular Lean proofs; order 10 had an exact
ordinary verified construction, and order 12 an independently checked
terminal seed. This completes the previously missing orders 11, 13,
14, 15 and 16, using the same ordinary terminal assembly theorem.
These are not new monolithic Lean submissions.

`finite_order_pipeline.sh N` regenerates the symbolic core and the
quartic/exception/boundary terminal network with the specified single
promotion. The independent `verify_terminal.py` replays the exact
whole-orbit representative certificate and checks all root, exception,
color, safety, boundary and actual join obligations. No full 5^N word
is needed. Results:

| Order | Ordinary whole orbits | Core whole orbits | Verification seconds |
|---:|---:|---:|---:|
|11|8046|14|2.006|
|13|16103|15|2.041|
|14|22128|17|2.781|
|15|30495|16|4.329|
|16|39627|18|5.161|

All finite orders 3 through 16 are therefore established locally in
one of the above exact modes. For n=1 the alphabet itself works;
order 2 follows the already checked general H2 theorem. The remaining
five-letter mathematical task is the uniform N>=17 argument, and H4
also includes every larger alphabet.

The compressed terminal data is archived as consecutive numbered raw
binary parts. Concatenate in lexicographic order and verify the hash:

```sh
for n in 11 13 14 15 16; do
  cat terminal-seed-$n.json.gz.part* > terminal-seed-$n.json.gz
  sha256sum -c terminal-seed-$n.sha256
  python verify_terminal.py terminal-seed-$n.json.gz
done
```
