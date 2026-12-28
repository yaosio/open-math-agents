# Six-state shift-overflow counter: exact macro acceleration, not a nonhalting proof

Target: [bb6-two-unused-counter](https://lefttosolve.com/cs/p/bb6-two-unused-counter), machine
`1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---`.
This is a modified Skelet 26, with an added F0 step between E0 and C0.
Prior work: [Skelet 26 wiki](https://wiki.bbchallenge.org/wiki/Skelet_26),
[Coq-BB5 Skelet26 proof](https://github.com/ccz181078/Coq-BB5/blob/main/BusyCoq/Skelet26.v),
and [Shawn Ligocki's shift-overflow explanation](https://www.sligocki.com/2023/02/05/shift-overflow.html).
The old proof cannot simply be transferred: the left counter now uses five cells instead of four, changing the shifted resets.
The LTS board previously reported raw simulation to 300 million and an unsuccessful macro attempt.

## Representation

The two-stack simulator uses nearest-head bits first; right stack includes the head.
Let L(n) = sum of the binary digits of n at positions 5i+4, and
R(m) = concatenation of pairs 1,d_i starting with the least significant binary digit of positive m.
Define D(n,a,m) as state D with combined left-and-head word L(n), right suffix 101a R(m).
E_s(N,a,M) means the same configuration with combined left-and-head word L(N) shifted right by s.
E_s is notation for a D configuration, not machine state E.

### Normal increment
When m is not all ones, D(n,a,m) advances to D(n+1,a,m+1).
D0 E0 F0 C0 A1 consumes a trailing left one in five steps and makes a run of five ones; the following B scan
clears the run, giving ten steps per trailing left one. The final left-zero rewrite and B scan begin the right
increment. C scans the carry on the right, and A/D return over alternating pairs; each trailing right one costs four
additional transitions. The fixed transition count is 26. The flag is preserved.
Hence the count of g successive ordinary increments is
`40g+10(popcount(n)-popcount(n+g))+4(popcount(m)-popcount(m+g))`.
This follows by telescoping the identity trailingOnes(x)=1+popcount(x)-popcount(x+1).
It also applies to a fixed-width aligned suffix when the increment does not change the prefix.
The symbolic left-digit and B/C run primitives are independently kernel checked in CounterTape.lean;
the full macro composition is ordinary mathematics with explicit tape replays, not a checked Lean machine theorem.

## Overflow and shifted reset (flag 0)

Let b(M)=2^bitlength(M)-1-M. At an overflow D(n,0,2^k-1), assuming 0<=n<2^k,
the first shifted configuration is E_1(n+1,1,2^k), at a cost 31+10 trailingOnes(n)+4k.
In E_1(N,a,M), write N=2^j(2Q+1) and g=2^j-1.
If g<=b(M), fill the low j zeros in g normal increments, then perform the shifted carry.
The right argument of the shifted carry is M+g. The explicit tape rewrites are:

* even j: D(Q,0,(4(M+g)+2a+1)*2^(5j/2)), cost 15j+14 after the g increments;
* odd j: E_4(2Q+1,0,(4(M+g)+2a+1)*2^((5j-1)/2)), cost 15j+13 after increments.
  Exactly eight more steps consume the lowest bit and lead to E_1(Q,1,(4(M+g)+2a+1)*2^((5j+1)/2)).
  If Q=0 this is empty-left D(0,1,...), outside the flag-zero map.

The g increments are allowed at every iteration: initially N<=b(M)+1; since N=2^j(2Q+1), g<=b(M)
and Q<=b(M)-g. For an expansion M'=(4(M+g)+3)*S, its exact new gap satisfies
b(M')+1=S*(4*(b(M)-g)+1), so Q<=b(M')+1. Lean checks the arithmetic lemma and width argument.
Thus the only remaining condition to stay in flag zero is that N=n+1 has a set bit at an even position (0-indexed).
This is **not universal**: k=3,n=6 succeeds once but maps next to k=6,n=31, where n+1 has only an odd-indexed bit.

### Closed reset formula

Let e be the least even-indexed 1 bit of N. Enumerate the set bits in positions 0..e in order p_i,
starting p_(-1)=-1. Put s=5e/2+2 and j_i=p_i-p_(i-1)-1.
Then
`r = sum_i (2^(j_i+2)-1)*2^(s-5*(p_(i-1)+1)/2-2)`.
All previous indices are odd, so these integer exponents are well defined.
After the reset, the right counter has value 2^(k+s)+r and left value Q=floor(N/2^(e+1)).
Filling to the next overflow gives exactly
`K=k+s+1, N_next=2^(K-1)+Q-r`.
This is implemented independently in independent_map.py, with the same 100,000 states as the iterative map.

Flag-one partial analysis: D(n,1,2^k-1) reaches E_4(2(n+1),0,2^(k-1)).
If E_4(N,a,M) has N=2^v(2Q+1), v>=1, fill 2^v-1 ordinary increments if safe.
The shifted reset with v even yields E_1(Q,0,(4(M+g)+2a+1)*2^(5v/2-1));
with v odd it yields E_2(Q,1,(4(M+g)+2a+1)*2^((5v-1)/2)).
The latter can eventually hit F1 when Q>0 and the low-zero carry reaches its special bit.
These branches are exploratory and not used in counted_overflow.py.

## Reproduction and results

From this folder: `python source/counted_overflow.py 100000`, `python source/independent_map.py`, `python source/benchmark.py`.
The initial configuration is blank; the exact ordinary tape macro reaches D(268311340,0,2^29-1) after 10,733,464,939 steps.
432 independently selected small overflow cases were checked for exact configuration and exact step count against the
lower-level tape simulator, and 100,000 subsequent overflow transitions obey the conditional map.
The right counter then has 860,094 binary digits, and the exact step count has 860,099 binary digits
(at least **258,916 decimal digits**, SHA256 of Python hex string in results/counted-overflow.log).
This is a finite computational lower bound conditional on the proved ordinary macro rewrites, not a formal LTS solution.
The same 200 cycles took 54.021 seconds using lower-level run skips and 0.000897 seconds using the counted map,
about 60,199 times faster on the same environment; the final configuration and exact count match.
The count includes all skipped transitions, not merely macro calls.
Independent direct-map replay agreed in all 100,000 checked cycles. The largest observed least-even set index is 232;
the longest observed interval between mixed-parity high-marker insertions is 57 cycles. Neither is a uniform theorem.

## Remaining mathematical problem
Prove an invariant of the actual orbit ruling out dangerous odd-position-only bit patterns, or characterize all
flag-one returns and show safety. The magnitude inequality alone is insufficient. A mixed-parity top-bit argument
works for a single step if the lower borrow cannot change the protected markers, but a uniform guarantee that
such a marker survives is not established. Do not extrapolate the finite evidence to nonhalting.
No full LTS proof or disproof was submitted. The Lean files check only reusable arithmetic and tape primitives.
