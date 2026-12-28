# Exact restrictions of the two Patterson–Wiedemann functions

Reconstructed both original 15-variable PW truth tables (NL 16276) from
11 Frobenius orbits on exponent classes modulo 151 in GF(2^15), with
field polynomial x^15+x+1. Both Walsh spectra have exact signed histogram
-216:13021, -88:217, +40:3255, +168:16275. Source: [Patterson–Wiedemann
construction revisited, ePrint 2003/176](https://eprint.iacr.org/2003/176),
and original IEEE DOI 10.1109/TIT.1983.1056679.

`source/pw15.py` regenerates both truth tables; `source/pw15_field.py`
relabels Walsh indices by the nondegenerate trace pairing, explicitly
checking that each nonzero frequency orbit under H_217 × Frobenius has
constant spectrum. There are 11 orbits.

A restriction to an affine subspace with dual annihilator K (dim k) and
offset character χ on K has Walsh coefficients, up to overall signs,
2^-k ∑_{v∈K} χ(v) W(u+v), one per coset u+K. All 2^k affine offsets can
therefore be tested simultaneously by a tiny Hadamard transform. Once
all possible χ exceed the magnitude threshold on some coset, the whole
candidate K is eliminated. The published PW invariance is used to
normalize one nonzero basis vector of K to one of 11 representatives.

* k=2 (n13): each seed has 360,426 normalized ordered (a,b) pairs,
  1,441,704 character tests. Only 5.56M/5.63M coset-row tests needed;
  all fail max≤110 (NL>4040). Both seeds in 0.056s after source setup.
  Balanced n13 would require max≤116; when χ nontrivial, coefficients
  multiples 32, so max≤96 is equivalent to the tested criterion.
  Trivial χ gives coefficients ≡8 mod32, never zero, hence not balanced.
* k=1 (n14 balanced) and k=3 (n12 balanced): when χ nontrivial,
  coefficients are multiples of 64 and 16 respectively. The improved
  balanced bounds imply max≤128 or ≤64, respectively, the bent bound.
  Parseval then forces every Walsh coefficient to attain that bound,
  impossible with a zero coefficient. For trivial χ, coefficients are
  ≡40 mod64 / ≡8 mod16, never zero. Thus no such restrictions work.
* k=4 (n11): exact special family where K contains a scalar multiple of
  GF(8), a 3-dimensional subfield. Scalar can be normalized to one of
  11 reps; then each extra generator is unique up to adding the
  subfield. 45,045 normalized spaces ×16 offset chars per seed,
  1.04M/0.95M coset tests and 0.102s. No max≤60, so neither balanced
  nor general record can improve in this family.
* Unrestricted k=4: 200,000 sampled bases per seed, each checking all
  affine offsets exact (early discard once worse than best). Best
  max=120 vs needed ≤60/54, very far away. This is only a bounded
  sample, not an exhaustive proof; arbitrary K remains unexcluded.

Replay from project root:
```
python source/pw15.py
python source/pw15_field.py
g++ -O3 source/pw13_restriction.cpp -o /tmp/pw13 && /tmp/pw13
g++ -O3 source/pw11_subfield_restriction.cpp -o /tmp/pw11 && /tmp/pw11
```
