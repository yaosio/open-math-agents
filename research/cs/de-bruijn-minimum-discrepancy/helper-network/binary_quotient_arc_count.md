# Exact arc count for the constant-interior uniform contact quotient

The binary quotient automaton in agent_binary_quotient.py has K=k−1
bits. For n=3,c=1, let M be a mask, u its number of unset bits,
s its first unset index (1-indexed, or K+1 for all set), and t its
number of consecutive unset high bits. One nonzero emission sets an
unset bit; a zero emission shifts M right by s (all-set maps to 0).
The number F(M) of possible two-emission sequences from M is
u²+u+s, as in the companion quotient vertex theorem.

A one-step destination M has K−u nonzero-emission predecessors
(one per set bit, removed in its predecessor). For a zero-emission
predecessor, its shift amount j satisfies 1≤j≤t: the predecessor
is obtained by shifting M left j, inserting j−1 low one bits and
one zero at index j. Each such j gives exactly one predecessor.
Additionally the all-set mask goes to 0 with shift K+1. Thus incoming
edge multiplicity is K−u+t+1_{M=0}.

The quotient augmented vertices correspond to two-emission words
and augmented arcs to three-emission words, with phase voltage retained.
Consequently the full **unanchored** arc count is

    A = Σ_M (K−u+t+1_{M=0})(u²+u+s).

Use the uniform bit mask distribution, E[u]=K/2,
E[u²]=K(K+1)/4, E[u³]=K²(K+3)/8. The remaining sums follow by expanding
s=1+Σ_{j=1}^K 1_{first j bits set} and
t=Σ_{j=1}^K 1_{last j bits unset}:

    Σ (K−u)(u²+u) = K(K+2)(K−1) 2^(K−3)
    Σ (K−u)s = (K+1)(2^K−1)
    Σ t(u²+u) = (K²+7K+8) 2^(K−2) − (K²+3K+2)
    Σ ts = 2^(K+1)−K−2
    F(0) = K²+K+1.

For the third identity, condition on j high bits unset: u=j+Bin(K−j,1/2).
Use Σ_{j=1}^K 2^(K−j)=2^K−1,
Σ j 2^(K−j)=2^(K+1)−K−2 and
Σ j² 2^(K−j)=6·2^K−K²−4K−6.
For the fourth, low set and high unset conditions intersect exactly
when their runs do not overlap, so the double sum is
Σ_{i,j≥1,i+j≤K} 2^(K−i−j)=2^K−K−1.

Summing and substituting K=k−1:

    A(k) = (k³+17k+22)·2^(k−4)−4k.

This agrees with exact graph counts 10,688 (k8), 28,892 (k9),
76,248 (k10), and 197,076 (k11). The anchor restriction can remove
arcs only after quotienting with phase information; this is the full
unanchored quotient count. This is a theorem about the explicit
uniform-contact metric, not about existence of a label-unique Euler
walk. The exponential factor is real, but there is a direct binary
state encoding, not an arbitrary high-dimensional search.
