# Elementary specialization of the Sinha–Lovitz near-quadratic lower bound

**Attribution and scope.** Pulkit Sinha and Benjamin Lovitz, [*Improved bounds on stabilizer extent and Clifford rank*](https://arxiv.org/abs/2610.06819), arXiv:2610.06819 (5 October 2026), prove \(\Omega(n^2/\log n)\) for exact quadratic-phase representations of AND; see Corollary 1.4 and Sections 3–5 in the [full text](https://arxiv.org/html/2610.06819v1). The following is a self-contained specialization of their code-clustering and block-elimination strategy to **real functions on a binary vector space**. It avoids quantum states, entanglement, operator norms, and coefficient-norm minimization, and is intended as a possible formalization route. It is not a new asymptotic bound or a claim to have solved the exponential conjecture.

## 1. Atoms and signed shifts

Use the real Hilbert space of functions on \(V=\mathbb F_2^n\), with normalized inner product

\[
\langle f,g\rangle=2^{-n}\sum_{x\in V} f(x)g(x),\qquad \|f\|_\infty=\max_x|f(x)|.
\]

An atom is a function \(u(x)=2^{d/2}1_A(x)(-1)^{Q(x)}\), where \(A=x_0+W\) is a nonempty affine subspace of codimension \(d\), and \(Q:V\to\mathbb F_2\) is quadratic (degree at most two). The normalization gives \(\|u\|_2=1\), and \(\|u\|_\infty=2^{d/2}\). Ordinary quadratic phases are exactly the atoms with \(d=0\). The codimension \(d\) will account for the cost of projections.

A signed shift-modulation is the linear orthogonal operator

\[
g_{a,b,c}f(x)=(-1)^{b\cdot x+c} f(x+a),\qquad a,b\in V,\ c\in\mathbb F_2.
\]

These operators form a finite group. Two such operators commute up to sign; multiplication and sign are immediate by substitution. Trace is zero unless \(a=b=0\): a nonzero \(a\) gives a permutation without fixed inputs, while \(a=0,b\neq0\) gives a diagonal character whose signs sum to zero. The signed identity has trace \(\pm 2^n\).

For an atom \(u\) as above, let \(H_u\) be its stabilizer, the subgroup of signed shifts fixing \(u\). Then:

- Its translations must lie in \(W\). For each \(a\in W\), the equality on \(A\) is \(Q(x+a)+Q(x)=b\cdot x+c\). The left side is affine linear in \(x\), so exactly \(2^d\) choices of \(b\) extend its linear part on \(W\), and for each such \(b\) there is a unique \(c\). Thus \(|H_u|=2^{n-d}2^d=2^n\).
- Each \(g\in H_u\) is an involution: \(g^2\) is a signed identity, and cannot be \(-I\) because \(g u=u\neq0\).
- These operators commute: any two that anticommute could not both fix the nonzero vector \(u\).
- There is an orthonormal basis of the whole function space consisting of signed-shift images of \(u\), all of support codimension \(d\). Translate \(u\) to each coset of \(W\), and on each coset multiply by all characters of \(W\), extended to \(V\). Distinct cosets are disjoint, and within any coset the characters are orthogonal. There are \(2^d2^{n-d}=2^n\) vectors. Every such vector is a simultaneous eigenvector of \(H_u\), since signed shifts commute up to sign.

For every involutive signed shift \(g\), the map \(Q_g=(I-g)/2\) sends an atom to zero or to a scalar multiple of an atom of support codimension at most \(d+1\). Indeed:

- If \(a\in W\), the supports of \(u\) and \(g u\) agree. Their phase ratio on \(A\) is the sign of an affine-linear function (the quadratic derivative plus modulation). Their difference restricts the original atom to the level set of that affine-linear function, which is empty, all of \(A\), or an affine hyperplane of \(A\).
- If \(a\notin W\), the two supports \(A\) and \(A+a\) are disjoint. Their union is affine with parallel space \(W+\langle a\rangle\). Parametrize its inputs as \(x=x_0+w+\tau a\). On the first coset the phase exponent is \(Q(x_0+w)\); on the second it is \(Q(x_0+w)+1+c+b\cdot(x_0+w+a)\). Their difference is affine linear in \(w\), so the glued exponent is quadratic in \((w,\tau)\). Extend these affine coordinates to the ambient space. The new support codimension is \(d-1\).

## 2. Common fixed spaces and merging

A code in this note means the common fixed space \(C_H\) of a subgroup \(H\subseteq H_u\) for some atom \(u\). Its orthogonal projector is

\[
P_H=\frac{1}{|H|}\sum_{g\in H}g.
\]

Indeed, group averaging is idempotent, self-adjoint, and its image consists exactly of fixed vectors. Since \(H\) does not contain \(-I\), the trace calculation gives \(\dim C_H=2^n/|H|\).

If such a code contains an atom of support codimension at most \(d\), it has an orthonormal basis consisting of the signed-shift images of that atom that are fixed by \(H\), by the simultaneous eigenbasis construction above. For every \(v\in C_H\),

\[
\|v\|_\infty\leq2^{d/2}\sqrt{\dim C_H}\|v\|_2,
\tag{1}
\]

by expanding in that basis and applying Cauchy–Schwarz.

Suppose \(C_{H_1},C_{H_2}\) have dimensions \(d_1,d_2\), their projectors satisfy \(\tau=\operatorname{Tr}(P_1P_2)>0\), and \(H=H_1\cap H_2\). The code for \(H\) contains both original codes. No signed operator \(g\in H_1\) can have \(-g\in H_2\): that would place the two codes in orthogonal eigenspaces, forcing \(\tau=0\). The trace of \(gh\) is zero unless \(g,h\) match up to sign, and opposite signs have been excluded. Thus

\[
\tau=\frac{2^n|H|}{|H_1||H_2|},
\qquad \dim C_H=\frac{d_1d_2}{\tau}.
\tag{2}
\]

For \(v_i\in C_{H_i}\), expanding in orthonormal bases and applying Cauchy–Schwarz also gives

\[
|\langle v_1,v_2\rangle| \leq \sqrt{\tau}\,\|v_1\|_2\|v_2\|_2.
\tag{3}
\]

Indeed, \(\tau\) is the sum of the squares of the inner products of pairs of basis vectors. This remains true if \(\tau=0\).

## 3. Clustering dichotomy

Fix integers \(K\geq2\) and \(2\leq r\leq K\), and put \(D=(2K)^{4r}\). Let \(v\) be a combination of \(t\leq K\) atoms, all of support codimension at most \(d\).

Begin with singleton clusters of atoms and their one-dimensional codes \(C_{H_u}\). Whenever a pair of cluster codes has \(\operatorname{Tr}(P_iP_j)\geq(2K)^{-2}\), merge their index sets and keep their common stabilizer constraints \(H_i\cap H_j\). By (2) a cluster of \(q\) indices always has code dimension at most \((2K)^{2(q-1)}\). Stop if a cluster first reaches \(r\) indices. It then contains between \(r\) and \(2r-2\) indices, and its code has dimension at most \(D\).

Otherwise the procedure terminates with some clusters, all of fewer than \(r\) indices. Write \(v=\sum_i v_i\) in their contributions; the code dimensions satisfy \(d_i\leq(2K)^{2(r-2)}\), and their number is at most \(K\). By (3),

\[
\left\|\sum_i v_i\right\|_2^2
\geq \sum_i \|v_i\|_2^2
-\frac{1}{K}\sum_{i<j}\|v_i\|_2\|v_j\|_2
\geq \frac12\sum_i\|v_i\|_2^2.
\]

Each code contains an original atom and thus obeys (1). The triangle and Cauchy–Schwarz inequalities give

\[
\|v\|_\infty^2
\leq 2^d\left(\sum_i\sqrt{d_i}\|v_i\|_2\right)^2
\leq 2^d\left(\sum_i d_i\right)\left(\sum_i\|v_i\|_2^2\right)
\leq 2^d D\|v\|_2^2.
\tag{4}
\]

We have a dichotomy: either a single code of dimension at most \(D\) contains \(r\) or more of the displayed atoms, or (4) holds. Only the elementary trace and inner-product overlap are used.

## 4. Support elimination

Suppose initially that a nonzero function \(v\) of support cardinality \(S_0\) is a combination of at most \(K\) atoms of codimension at most \(d_0\). Keep \(K,r,D\) fixed as above. We iterate the clustering dichotomy, preserving nonzero functions.

- If the terminal bound (4) holds, then
  \[
  \|v\|_2^2\leq \frac{|\operatorname{supp}(v)|}{2^n}\|v\|_\infty^2
  \]
  implies \(|\operatorname{supp}(v)|\geq 2^{n-d}/D\) for the current codimension bound \(d\).
- Otherwise choose the code \(C_H\) containing at least \(r\) of the displayed atoms. If \(v\) is fixed by all \(g\in H\), it lies in this code, so (1) gives the same support bound.
- If \(v\) is not fixed by all of \(H\), choose \(g\in H\) with \(Q_g v\neq0\). The operator \(Q_g\) annihilates each of the at least \(r\) selected atoms, maps every other atom to a scalar atom or zero, and raises their codimension bound by at most one. Moreover the support of \(Q_g v\) lies in the union of the support of \(v\) and its translate by the shift of \(g\), so its size is at most double. Replace \(v\) by this nonzero function and continue.

Each elimination reduces the number of terms by at least \(r\), so the process terminates after some \(l\leq\lfloor K/r\rfloor\) eliminations. The final support has size at most \(2^l S_0\) and the final codimension bound is \(d_0+l\). By the stopping cases,

\[
2^l S_0\geq \frac{2^{n-d_0-l}}{D}.
\]

Taking logarithms gives the purely function-theoretic bound

\[
n\leq \log_2 S_0+d_0+4r\log_2(2K)+2\lfloor K/r\rfloor.
\tag{5}
\]

For the indicator of zero, \(S_0=1\), and the original full-support quadratic phases give \(d_0=0\). This is equivalent to AND by a translation, which preserves quadratic degree. If a representation has \(K\geq2\) summands, take \(L=\log_2(2K)\), \(r=\max(2,\lceil\sqrt{K/L}\rceil)\), which obeys \(2\leq r\leq K\) and \(\sqrt{K/L}\leq r\leq2\sqrt{K/L}\) for \(K\geq2\). Equation (5) yields

\[
n\leq10\sqrt{K\log_2(2K)}.
\]

Consequently \(n^2\leq100K\log_2(2K)\). If \(K\geq n^2\) the desired lower bound is immediate, and otherwise \(\log_2(2K)\leq1+2\log_2 n\). Hence \(K=\Omega(n^2/\log n)\). A single full-support phase clearly cannot represent the singleton indicator for \(n\geq1\).

This is an ordinary real finite-dimensional proof of the published superlinear lower bound, via the same essential clustering idea as Sinha–Lovitz but with only a single projection per elimination step and direct support estimates. Exponential rank, and even removing the logarithmic loss, remain outside the proof's scope.

