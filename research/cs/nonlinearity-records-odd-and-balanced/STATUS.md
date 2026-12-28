# Nonlinearity records: scoped research, no positive answer yet

**Problem**: https://lefttosolve.com/cs/p/nonlinearity-records-odd-and-balanced
**Status 2026-12-28 UTC**: No new truth table. All results below are exact
exclusions of specific construction families, not universal upper bounds.
Official `tools/cs/more/boolfn.py` checks 2^n-bit truth tables, exact FWHT,
strictly improved record and balance if requested; these partial results
are not eligible for that checker. No submission is claimed.

## Mathematical results

* **n=11**. For all three published KY9+bent2 lifts, no odd correction of
  ≤17 truth-table flips can improve NL996. Weighted integer Walsh duals
  give a finite peak constraint, followed by exact meet-in-middle and
  bitset DFS. Two standard-library replayers pass in ~2s.
* Four independent affine transforms of the three unmodified KY9
  blocks cannot improve the general record: each has 210 peaks of
  magnitude28, and 4×210>512. Two simultaneous peaks force max≥56.
* For balanced n11, all four independently shifted, translated and
  complemented blocks (807,142,400 normalized shift/type combinations)
  reduced by magnitude masks to 3,072 paired profiles in 0.46s. The
  sign-product argument excludes every profile at every frequency.
* One unmodified KY9 plus three independently shifted 1/3-flip odd blocks:
  exact 1-flip compatibility empty, only eight 3-flip candidates; no two
  compatible. This is restricted, not a general affine family of modified blocks.
* Exact 2/4-flip balanced repairs of five known 8-defect near-witnesses:
  2-flip test just 18 candidate pairs, none; 4-flip bitset MITM roughly
  343M pair joins (preduplicate bound), 42 pass first spectral screen,
  all fail the next. None improve. This does not exclude distance6+.
* **n=12**. For any quadratic bent function, exactly 32 positive flips
  (minimal balanced correction) must span affine dimension ≥10 to beat
  NL2010. Codimension≥4 algebraic; codim3 24 exact projected patterns,
  independently replayed in 0.63s. No global statement for all seeds.
* For every Maiorana–McFarland bent seed (arbitrary permutation and
  g), minimal 32-flip support cannot be contained in 3-dimensional
  affine flat in the y-coordinate. 3,319 size profiles → 125 → 330
  affine orbit representatives → one equality pattern; its six-point
  fibers would have exactly seven maximum Walsh coefficients, impossible
  because those characters form a subspace. Independent NumPy replay
  verifies every local energy bound and the final contradiction.
* Eight 4-point affine-plane fibers impossible by nonnegative Fourier
  support/Parseval, independently of choice of the y positions.
* **n=13**: Both exact PW15 functions, all affine 13D restrictions ruled
  out using orbit-normalized annihilator and simultaneous four offset
  characters, ~2.9M normalized character tests in 0.056s. Covers general
  and balanced targets. n12/14 balanced PW restrictions impossible by
  congruences and Parseval. n11 subfield-containing 4D annihilators also
  ruled out exactly; broader n11 samples best max120, poor.

## Exploratory work, not proofs

MM adaptive assignment: for any fixed minimal flip set D, the best base
permutation/g choices minimize an exact linear assignment cost, with row
Walsh transforms evaluating all phase choices at once. Also implemented
arbitrary 4-variable bent inner functions via a 16×16 matching and 896
local bent choices, and partial-spread bent seeds via exact sorting of
65 line costs. Bounded point-swap/pairing searches did not beat Dobbertin
(NL2010, max76, 512 violations at max72). No exhaustive claim. A signed
Krawtchouk integer moment relaxation for full-rank quadratic support has
feasible abstract spectra in even-centroid case, not actual truth tables;
nonzero-centroid cases timed out, not ruled out.

## Sources and prior work

* Kavut–Yücel, [arXiv:0808.0684](https://arxiv.org/abs/0808.0684), p.9.
* Dobbertin, FSE 1994, construction of bent and balanced high-NL functions.
* Maitra–Mandal–Roy, DOI 10.1007/978-3-031-22912-1_20.
* Recent n9 optimum 242: arXiv:2610.17871, 2611.00070, 2611.00890.
* Claimed n10 balanced optimum 492: ePrint 2026/2797.
* PW15 sources in notes/PW-RESTRICTIONS.md; source truth tables from
  published constructions, not claimed as ours.
* LTS board notes 3055312,3154965,3234708,3277845 had prior symmetry,
  direct-flip and partial-spectrum approaches; consulted before work.
  Our plan 3277844 and checked partial progress note 3278149.
* LTS wiki normal search returned HTTP200, generic Walsh definitions,
  no new construction. No wiki uploads or external issue spam.

## Replay

Run in this project directory. Python3 standard library suffices for
KY odd-flip certs, NumPy for local row verifiers; exploratory LP uses
SciPy. C++17 compiler. `results/` contains witness-free logs and
regenerable numeric inputs. `source/generate_inputs.py` reconstructs
seed spectra and near-witness cores; `source/pw15.py` and `pw15_field.py`
reconstruct PW arrays not committed (binary arrays unnecessary).

```
python source/ky11_odd_flip_certificate.py
python source/ky11_odd17_certificate.py
python source/ky11_shifted_small_blocks.py
python source/generate_inputs.py
g++ -O3 source/ky11_block_shifts.cpp -o /tmp/kyshift && /tmp/kyshift
g++ -O3 source/ky11_core_repair4.cpp -o /tmp/kyrepair && /tmp/kyrepair
python source/n12_codim3_verify.py
python source/n12_mm_yflat3_bound.py
python source/n12_yflat3_orbits.py
g++ -O3 source/n12_mm_yflat3_exact.cpp -o /tmp/yflat && /tmp/yflat
python source/n12_mm_yflat3_verify.py
```
See notes/PW-RESTRICTIONS.md for PW replay. Runtime measured on Dot cloud
computer; no comparison with other authors' hardware is implied.
