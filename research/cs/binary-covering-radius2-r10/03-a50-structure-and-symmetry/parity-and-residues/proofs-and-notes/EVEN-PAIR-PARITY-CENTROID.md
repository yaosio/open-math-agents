# Complement parity in the nonzero-centroid case

Let A be an even subset of F2^r, r>=4, and let Q(A)(d) be the unordered pair-difference multiplicity modulo two for d!=0, with Q(A)(0)=0. Write E for the set of nonzero directions of even multiplicity (including zero-multiplicity directions). Suppose the XOR centroid c of A is nonzero. Choose any hyperplane H whose character takes value 1 on c; write A0,A1 for the two halves translated into H, and E0,E1 similarly.

Both A halves are odd. On H, write J for the full indicator. The odd-unit identity Q(A0*A1)=Q(A0)+Q(A1) gives
    Q(A)|H = Q(A0*A1).
The cross parity is A0*A1, hence its complement is E1=J+A0*A1, an odd set. Since Q(J)=0 (dimension H>=3), J*(A0*A1)=J, and Q(f+g)=Q(f)+Q(g)+(f*g)_nonzero, we get
    Q(E1)=Q(A)|H + J_nonzero = E0.
Here each expression is an indicator over F2. This holds for EVERY hyperplane transverse to c, not merely one chosen split.

Two consequences: the complement parity E is completely determined by its outside half E1 via a quadratic map, and the affine direction span of E1 equals the span of E0 by odd parity inversion. Thus rank(E)=1+rank(E0), and |E1|>=rank(E). In the particular case |A|=50, C(50,2) odd, so |E| even; |E1| odd and |E0| odd. Therefore C(|E1|,2) is odd, forcing |E1|=3 mod4. If A covers all differences, |E|<=202, and in the split sizes a,b, |E1|<=ab-512 when r=10. In full rank E this forces at least11 even directions crossing any centroid-transverse hyperplane. These are necessary inequalities, not nonexistence.

The identity is ordinary mathematics (not yet Lean-checked). No priority claim.
