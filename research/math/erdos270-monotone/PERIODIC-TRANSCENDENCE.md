# Transcendence for eventual periodic increments in Erdős problem 270

## Statement and scope

**Theorem.** Let \(f:\mathbb N_{>0}\to\mathbb N\) be eventually nondecreasing. Suppose that there are integers \(a,c\geq1\) such that \(f(n+a)=f(n)+c\) for every sufficiently large \(n\). Then

\[
S(f)=\sum_{n\geq1}\frac{n!}{(n+f(n))!}
\]

is transcendental.

This covers every positive-rational-slope floor-affine function \(f(n)=\lfloor rn+\beta\rfloor\) eventually, every positive-slope integral affine function, and every eventually periodic word of nonnegative increments with positive sum per period. Finite changes in \(f\) change \(S(f)\) by a rational number and do not affect the conclusion.

The argument uses the refined Siegel–Shidlovskii theorem of Beukers and an elementary obstruction to rational hypergeometric antidifferences. It does **not** resolve the unrestricted monotone version of Erdős problem 270.

## 1. Lifting algebraic values to rational telescoping

**Lemma.** Let \(u_k\in\mathbb Q\setminus\{0\}\) for \(k\geq K\geq0\), and suppose that

\[
u_{k+1}/u_k=B(k)/D(k),\qquad B,D\in\mathbb Q[k],\quad c=\deg D-\deg B>0.
\]

Suppose the generating function \(F(z)=\sum_{k\geq K}u_k z^{ck}\) is an E-function. For any \(P\in\mathbb Q[k]\), algebraicity of \(\sum_{k\geq K}P(k)u_k\) implies existence of a rational function \(R(k)\in\overline{\mathbb Q}(k)\) satisfying

\[
R(k)u_k-R(k+1)u_{k+1}=P(k)u_k
\]

for every sufficiently large integer \(k\). Conversely, a rational function solution makes the sum rational.

**Proof.** Write \(\theta=z\,d/dz\). Comparing coefficients using the term ratio gives

\[
[D(\theta/c-1)-z^cB(\theta/c)]F(z)
 =D(K-1)u_K z^{cK}.
\tag{1}
\]

The degree of \(D\) exceeds that of \(B\), so the coefficient of the highest power of \(\theta\) is a nonzero constant. Consequently \(1,F,\theta F,\ldots,\theta^{r-1}F\), where \(r=\deg D\), satisfy a homogeneous first-order system over \(\mathbb Q(z)\) whose finite poles, if any, lie at zero. The constant component absorbs the inhomogeneous monomial in (1). If more derivatives are needed to include all powers occurring in \(P(\theta/c)\), adjoin them and differentiate (1); this adds no finite poles other than zero. All components are E-functions: multiplication of exponential Taylor coefficients by a fixed polynomial in their index preserves the height condition, and the finite-dimensional differential system supplies D-finiteness.

Suppose \(\alpha=P(\theta/c)F(1)\) is algebraic. Beukers' refined Siegel–Shidlovskii theorem, [Annals of Mathematics 163 (2006), 369–379, Theorem 1.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n1-p08.pdf), says that any homogeneous polynomial relation with algebraic coefficients among values of an E-function vector at a nonzero algebraic ordinary point of its differential system lifts to a polynomial-coefficient functional relation specializing to the given relation at that point. Here \(1\) is ordinary for the differential system. Include the constant component \(1\) so that the relation \(P(\theta/c)F(1)-\alpha=0\) is homogeneous of degree one. There is no linear-independence hypothesis on the vector. The lifted relation is

\[
p_{-1}(z)+\sum_{j=0}^{J}p_j(z)\theta^j F(z)=0,
\tag{2}
\]

with \(p_{-1},p_j\in\overline{\mathbb Q}[z]\), \(p_{-1}(1)=-\alpha\), and \(\sum_jp_j(1)(ck)^j=P(k)\).

For \(0\leq r_0<c\) and \(\ell\geq0\), put

\[
Q_{r_0,\ell}(k)=\sum_j [z^{c\ell+r_0}]p_j(z)(ck)^j.
\]

Only finitely many of these polynomials are nonzero. Taking coefficients of \(z^{ck+r_0}\) in (2) for all sufficiently large \(k\) gives

\[
\sum_{\ell\geq0}Q_{r_0,\ell}(k-\ell)u_{k-\ell}=0.
\tag{3}
\]

Evaluation at \(z=1\) sums all polynomial coefficients, so \(P(k)=\sum_{r_0,\ell}Q_{r_0,\ell}(k)\). Subtract (3), summed over \(r_0\), from the latter expression multiplied by \(u_k\). This gives

\[
\begin{aligned}
P(k)u_k
&=\sum_{r_0,\ell}\big[Q_{r_0,\ell}(k)u_k-Q_{r_0,\ell}(k-\ell)u_{k-\ell}\big]\\
&=T(k+1)-T(k),\\
T(k)&=\sum_{r_0,\ell}\sum_{j=1}^{\ell}Q_{r_0,\ell}(k-j)u_{k-j}.
\end{aligned}
\]

For fixed \(j\) the ratio \(u_{k-j}/u_k\) is a rational function of \(k\), by the term ratio assumption. Hence \(R(k)=-T(k)/u_k\) is rational and satisfies the desired equation. This proves the forward implication.

For the converse, average any rational function solution over the automorphisms of a finite Galois extension of \(\mathbb Q\) containing its coefficients; this produces a solution over \(\mathbb Q(k)\) since the equation is linear over \(\mathbb Q\). Telescope from a sufficiently large index where the solution has no poles. The terminal term tends to zero, since \(u_{k+1}/u_k=O(k^{-c})\) and any rational function has at most polynomial growth. The omitted finite initial terms are rational, proving rationality of the full sum. \(\square\)

The lemma is a reusable consequence of Beukers' lifting theorem: algebraicity reduces to an exact rational difference equation for this class of hypergeometric E-functions. It requires the E-function hypothesis, not merely convergence or hypergeometric coefficients. We make no claim of priority for the general lemma.

## 2. Grouping the series and checking E-function heights

Choose \(b\) with \(1\leq b\leq a\), and set \(N=ak+b\). For all sufficiently large \(k\) there are fixed integers \(d_0\leq d_1\leq\cdots\leq d_{a-1}\leq d_0+c\) with

\[
f(N+j)=ck+d_j\qquad (0\leq j<a).
\]

The last inequality uses eventual monotonicity and \(f(N+a)=ck+d_0+c\). The offsets \(d_j\) may be negative, since a finite prefix has been discarded. Write \(h=ck+d_0\), and let \((x)_q=x(x+1)\cdots(x+q-1)\), with \((x)_0=1\). Put

\[
L_j=j+d_j-d_0,\qquad L=L_{a-1},\qquad
0=L_0<L_1<\cdots<L_{a-1}=L\leq a+c-1
\]

(with \(L=0\) if \(a=1\)). Define the block sum and a base term by

\[
S_k=\sum_{j=0}^{a-1}\frac{(N+j)!}{(N+j+ck+d_j)!},
\qquad U_k=\frac{N!}{(N+h)!}.
\]

Then

\[
S_k=U_k\sum_{j=0}^{a-1}\frac{(N+1)_j}{(N+h+1)_{L_j}}.
\tag{4}
\]

For \(u_k=N!/(N+h+L)!\) this becomes

\[
S_k=P(k)u_k,\qquad
P(k)=\sum_{j=0}^{a-1}(N+1)_j(N+h+L_j+1)_{L-L_j}\in\mathbb Q[k].
\tag{5}
\]

Indeed, \(j+L-L_j=L-(d_j-d_0)\leq L\), so \(\deg P\leq L\). The ratio of \(u_k\) is

\[
\frac{u_{k+1}}{u_k}=\frac{(N+1)_a}{(N+h+L+1)_{a+c}},
\tag{6}
\]

whose denominator degree exceeds its numerator degree by \(c\).

Check the E-function condition for \(F(z)=\sum_{k\geq K}u_kz^{ck}\) directly. Equation (6) implies entire convergence. Its exponential Taylor coefficient at index \(ck\) is

\[
w_{ck}=(ck)!u_k
=\frac{(ak+b)!(ck)!}{((a+c)k+b+d_0+L)!},
\]

and all other coefficients are zero. Put \(e=d_0+L\), \(m=(a+c)k+b\). If \(e\geq0\), this coefficient is

\[
w_{ck}=\frac{1}{\binom{m}{ck}(m+1)_e}.
\]

If \(e<0\), it is instead

\[
w_{ck}=\frac{(m+e+1)_{-e}}{\binom{m}{ck}}.
\]

All factorials are well-defined for sufficiently large \(K\), even when \(e<0\). For a coefficient range \(k\leq J\), choose \(M_0\) larger than the factorial arguments and all factors in those finite products, with \(M_0=O(J+1)\). By Kummer's theorem,

\[
v_p\binom{m}{ck}\leq\lfloor\log_p m\rfloor
\]

since the valuation is a count of base-\(p\) carries and there are at most that many positions at which a carry can occur. Hence the binomial coefficient divides \(\operatorname{lcm}(1,\ldots,M_0)\). Each of the fixed finite-product factors also divides this least common multiple. A common denominator for all coefficients through index \(cJ\) thus divides

\[
\operatorname{lcm}(1,\ldots,M_0)^{1+\max(e,0)}.
\]

Its logarithm is \(O(M_0)=O(J+1)\), by the standard elementary Chebyshev estimate \(\log\operatorname{lcm}(1,\ldots,M_0)=O(M_0)\). The coefficient magnitudes are bounded by a fixed polynomial in \(J+1\), indeed by 1 if \(e\geq0\). Rational coefficients have only one embedding to consider. Thus their joint logarithmic height is \(O(J+1)\). The finite zero prefix causes no difficulty. Finally, (6) gives the differential equation (1), hence a homogeneous differential system including the constant function. Therefore \(F\) is an E-function in the standard (strong) sense.

It remains to prove nonexistence of the rational antidifference guaranteed by Section 1 if the sum were algebraic.

## 3. No rational telescoper: a pole and positivity argument

Suppose a rational function \(R\) satisfies

\[
S_k=U_kR(k)-U_{k+1}R(k+1).
\]

A rational telescoper relative to \(u_k\) would imply this, because \(u_k/U_k=1/(N+h+1)_L\) is rational. Work with a real or complex variable \(n=N\) instead of \(k\), so the shift becomes \(n\mapsto n+a\). Write

\[
h=sn+t,\qquad s=c/a>0,\qquad t=d_0-(c/a)b.
\]

Suppress the change of variable in \(R\), and define

\[
\begin{aligned}
D(n)&=(n+h+1)_{a+c},& B(n)&=(n+1)_a,\\
C(n)&=\sum_{j=0}^{a-1}(n+1)_j(n+h+L_j+1)_{a+c-L_j}.
\end{aligned}
\]

The ratio \(U_{k+1}/U_k=B(n)/D(n)\), together with (4), gives the rational-function identity

\[
D(n)R(n)-B(n)R(n+a)=C(n),
\tag{7}
\]

since equality at infinitely many sufficiently large indices is an identity.

### 3.1. Poles and behavior at infinity

The roots of \(B\) are \(-1,-2,\ldots,-a\). Those of \(D\), indexed by \(\ell=1,\ldots,a+c\), are

\[
n_\ell=-\frac{t+\ell}{1+s}.
\]

Their spacing is \(1/(1+s)<1\); the root interval has length strictly less than \(a\). Write \(M=n_1=-(t+1)/(1+s)\) for its largest root.

All poles of \(R\) are nonnegative integers lying in \([0,M]\). Indeed, consider any equivalence class of poles modulo translation by \(a\mathbb Z\). There are finitely many poles, so this class has a smallest and largest member in the ordering by integer multiples of \(a\). If \(p\) is the smallest, evaluate (7) locally at \(n=p-a\). The shifted function \(R(n+a)\) has a pole while the unshifted one does not; since \(C\) is polynomial, \(B(p-a)=0\). Thus \(p-a\in\{-1,\ldots,-a\}\), and \(p\) and every other member of its class are nonnegative integers. At its largest member \(q\), the unshifted function has a pole and the shifted one does not, so \(D(q)=0\), giving \(q\leq M\). These arguments do not assume simple poles. In particular, if \(M<0\), \(R\) is a polynomial.

At positive infinity \(B(n)/D(n)=O(n^{-c})\), and

\[
\frac{C(n)}{D(n)}
=\sum_{j=0}^{a-1}\frac{(n+1)_j}{(n+h+1)_{L_j}}
\longrightarrow p_\infty:=\sum_{j:\,d_j=d_0}(1+s)^{-j}>0.
\]

After dividing (7) by \(D(n)\), positive degree at infinity for a rational function \(R\) would make the left side unbounded, since the shifted term has order lower by \(c\); negative degree would make the limit zero. Hence \(R(n)\to p_\infty>0\). In the case \(M<0\) this implies \(R=p_\infty\), a positive constant.

When \(M\geq0\) we have the stronger conclusion

\[
R(n)>0\qquad\text{for every real }n>M.
\tag{8}
\]

In fact, all factors in \(B(n),D(n)\) and the product expressions for \(C(n)/D(n)\) are positive for \(n>M\geq0\). Iterate the relation

\[
R(n)=\frac{C(n)}{D(n)}+\frac{B(n)}{D(n)}R(n+a)
\]

in steps of \(a\). All inhomogeneous contributions are strictly positive, and the remainder tends to zero, since the product of successive \(B/D\) ratios decays (eventually each is at most \(1/2\)) and \(R\) tends to \(p_\infty\). This represents \(R(n)\) as a real strictly positive convergent sum, establishing (8) even for proposed complex rational solutions.

### 3.2. Evaluation at the final block roots

First suppose \(a\geq2\), so \(1\leq L\leq a+c-1\). Consider the consecutive roots \(n_L,n_{L+1}\) of \(D\); their spacing lies strictly between 0 and 1, so they cannot both be integers.

Every term of \(C(n_{L+1})\) vanishes, because the factor \((n+h+L_j+1)_{a+c-L_j}\) includes \(n+h+L+1\). At \(n_L\), only the summand with \(j=a-1\) survives, since \(L_j<L\) for all other indices. If \(n_L\) is nonintegral, it is neither a pole of \(R\) nor a root of \(B\). Equation (7) then gives

\[
R(n_L+a)=-\frac{C(n_L)}{B(n_L)}
=-\frac{(n_L+h+L+1)_{a+c-L}}{n_L+a}.
\tag{9}
\]

Its numerator rising factorial equals \((1)_{a+c-L}>0\), since \(n_L+h+L=0\).

**Case \(M\geq0\).** Every root \(n_\ell\) of \(D\) satisfies \(n_\ell+a>M\), since the root interval has length less than \(a\). If \(n_L\) is nonintegral, (9) is strictly negative, contradicting (8). Otherwise \(n_{L+1}\) is nonintegral, so evaluating (7) at it (where \(C\) vanishes, \(B\neq0\), and \(R\) is finite) gives \(R(n_{L+1}+a)=0\), again contradicting (8).

**Case \(M<0\).** Here \(R=p_\infty>0\) is constant. Evaluating (7) at \(n_{L+1}\), where \(C\) vanishes, forces \(B(n_{L+1})=0\). Thus \(n_{L+1}\in\{-1,\ldots,-a\}\). Its consecutive root \(n_L\) is nonintegral and satisfies \(n_L+a>0\), since \(n_L>n_{L+1}\geq-a\). Equation (9) gives a negative value for the positive constant \(R\), a contradiction.

**Case \(a=1\).** Then \(L=0\), \(C=D\), and \(D\) has \(1+c\geq2\) distinct roots spaced strictly less than 1. At least one root \(n_\ell\) is nonintegral, and evaluating (7) there forces \(R(n_\ell+a)=0\). This contradicts (8) when \(M\geq0\), or positivity of the constant \(R\) when \(M<0\).

Thus no rational telescoper exists, for any offset \(t\).

## 4. Conclusion and references

By (5), the series tail is \(\sum_{k\geq K}P(k)u_k\). Section 2 verified all E-function and ratio hypotheses of Section 1. Algebraicity of the tail would consequently yield a rational telescoper relative to \(u_k\), hence one relative to \(U_k\), contrary to Section 3. Therefore the tail, and consequently \(S(f)\), is transcendental. \(\square\)

### References

- T. Crmarić and V. Kovač, [On the irrationality of certain super-polynomially decaying series](https://arxiv.org/abs/2504.18712), 2025. Establishes unrestricted counterexamples and the measure-zero result for monotone functions.
- F. Beukers, [A refined version of the Siegel–Shidlovskii theorem](https://annals.math.princeton.edu/2006/163-1/p08), *Annals of Mathematics* 163 (2006), 369–379, Theorem 1.3 (PDF linked in Section 1).
- Prior related work on the integer-affine case: [Transcendence in the Affine Case of Erdős Problem 270](https://github.com/clambro/erdos-270-transcendence), 2026 manuscript/repository. The present argument treats arbitrary positive periodic increment patterns, a broader class than integer-affine functions.
- Classical background on rational hypergeometric antidifferences: Gosper's algorithm. The proof above gives a direct elementary obstruction for this particular rational equation rather than relying on computation.

This is an ordinary mathematical proof, not a completed Lean formalization. A targeted literature search found the affine-case work but no matching periodic-increment theorem; this is not a priority claim. For the general reusable lemma, the literature includes classical work on arithmetic values of hypergeometric E-functions and algorithms for exceptional values, as well as rationality criteria for the special class of polynomial Cantor sums, for example R. Tijdeman, [On irrationality and transcendency](https://pub.math.leidenuniv.nl/~tijdemanr/tijsho3.pdf), Sections 4–5. The general eventually nondecreasing divergent \(f\) in Erdős problem 270 remains unresolved by this result.

