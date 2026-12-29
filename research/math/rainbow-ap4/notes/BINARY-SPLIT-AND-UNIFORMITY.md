# Binary merging: universal 2–2 progression density and a split-uniformity criterion

Ordinary mathematical arguments; original balanced 4-color conjecture still open. A reusable quantitative lower bound independent of the structure of either merged side.

## Universal binary 2–2 lower bound

Let Z_p be an odd prime cyclic group, p>4, and z:Z_p→{−1,+1}. Write c=(E z)^2, t=E_{x,d} z(x)z(x+d)z(x+2d)z(x+3d), averages including d=0. Any two distinct affine coefficient positions are uniformly independent as x,d vary, since their difference is invertible modulo p. In particular all pair correlations in a 4-AP equal c.

Let w(x,d)=z(x)z(x+d)z(x+2d)z(x+3d), and w'=w(x+d,d). Their product equals z(x)z(x+4d), with mean c; each individually has mean t. Since (1+w)(1+w')>=0 pointwise, 1+2t+c>=0, i.e. t>=−(1+c)/2. The balanced 2–2 indicator for four signs s_0,...,s_3 is the exact identity

    8·1_{sum s_i=0} = 3 − sum_{i<j} s_i s_j + 3 product_i s_i.

This follows by the three possible absolute sums 0,2,4, or by the 16 tiny cases in the local Lean proof. Therefore

    P(2–2 AP4) = 3/8 − 6c/8 + 3t/8 >= 3/16·(1−5c).

For a balanced four-coloring p=4q+r, merge any two colors into side U and the other two into V. Their size difference is at most3, so c<=9/p². Consequently the probability of a 2–2 split among all AP4s is at least 3/16−135/(16p²). No 2–2 AP can have d=0. Equivalently when averaging only d!=0, the pair correlation is c'=[(sum z)^2−p]/[p(p−1)]<=0 for p>=11, so the same argument gives the clean >=3/16.

## Quantitative sufficient condition for a rainbow 4AP

Let individual indicators A,B,C,D, merged u=A+B,v=C+D and signed differences f=A−B,g=C−D. By expansion over the six choices of the two U positions I={i,j}, with complement {k,l}, the rainbow progression probability equals

    (1/4) ∑_I E[(u_i u_j−f_i f_j)(v_k v_l−g_k g_l)].

The main term is exactly (1/4)P(2–2 split). The three other expanded terms for each I involve f, g, or both. The standard four-term progression generalized von Neumann inequality bounds the absolute average of such a term by ||f||_{U³}, ||g||_{U³}, or min(||f||_{U³},||g||_{U³}), respectively (all remaining factors bounded by1, p>3). Hence

    P(rainbow AP4) >= 3/64·(1−45/p²)
                     − (3/2)(||f||_{U³}+||g||_{U³}+min(||f||_{U³},||g||_{U³})).

In particular for large p, if both signed differences have U³ norm strictly below 1/96 by a fixed margin, then the coloring contains a rainbow 4AP. More generally the sum of the two norms and their minimum being <1/32−45/(32p²) suffices. **This does not require the merged indicators u,v or individual colors to be uniform**: the merged partition can be highly structured, but a pseudorandom splitting of each side into its two colors forces a rainbow. For any rainbow-free balanced coloring every pairing of its colors must fail this explicit criterion. The argument uses standard U³ inequality; not a new norm estimate or a proof that actual colorings must satisfy the hypothesis.

Prior board #2543268 discussed random-like colors/nilmanifold approaches; this is a different direct unconditional split-density lemma and a quantitative relative-uniformity sufficient condition. All polynomial identities exact, no exhaustive p-range used.
