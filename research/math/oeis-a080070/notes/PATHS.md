# Exact path update

Write a plane forest as a final-root cons tree: for nonzero vertex x, p[x] is its preceding sibling (the final root of its prefix), c[x] is its final child. The forest's external pointer r is its final root; zero is empty. This is an ordinary binary tree on the existing birth labels. Let tip(x) follow c until it ends. The directed c edges have indegree at most one, and form disjoint finite paths. Each path head other than r is the target of exactly one p edge; the root head is the exception.

Put M(A+[B])=[M(A)]+M(B), with the last root's label retained by the new first root. By structural induction the final root of M(X) is tip(r). The new preceding-sibling edge at y=c[x] points to x; all other preceding-sibling edges absent. The new final child of x is tip(p[x]) when p[x] is nonempty, and zero otherwise: its new child forest is M(A). Prefixing the fresh leaf n+1 adds new p edge old-root -> n+1. Thus at every iteration:
- child paths are reversed into preceding-sibling paths;
- each preceding-sibling edge x -> y is redirected into a child edge x -> tip(y);
- the old root path's tip is the new root;
- one new preceding-sibling edge old root -> fresh label is added.

This proves the compact algorithm: traverse each old c path backwards from its tip, find its head, look up the unique old p edge targeting that head, and assign new c edge to tip. The root path gives only the new root. Store inverse p and both directions of c; inverse new p is simply old c plus fresh->old-root. No full transformed tree or intermediate tip array is needed.

The mark at n (terminal root has no child) is equivalent to r(n+1)=r(n) since tip(r(n))=r(n) iff root has no child. In a labeled forest, the last preorder vertex is its rightmost leaf, and the last postorder vertex is the final root. Induction gives post(M(T))=pre(T), hence post(T_(n+1))=(n+1)::pre(T_n). Equivalently, except the initial case, a mark at n is exactly repetition of the last preorder label from n-1 to n. This suggests charging repeated pairs to distinct other steps; naive per-label charging fails (there are repeated marks at a label without enough other visits).

Edge identities: attach a born-at-n token to the new p edge, carry old p tokens forward to c edges and old c tokens to reversed p edges. This is a bijective token transport (edge types alternate). For each noninitial mark, the token of its incoming old root path edge gives a candidate charge; exact 10000-term audit finds 497 repeated token uses, so a single previous-edge injection is false. The two fresh labels at n+1,n+2 after mark n form both children of the old root in binary pointer structure at n+2; subsequent updates need not keep them close (distance>2 first at mark 1, time 8; test through 500). Do not treat these abandoned candidates as proofs.

Finite-sample linear LP using 239 local tree-shape counts, root path features, and phase counts did not fit the desired one-step nonnegative potential Q_{n+1}-Q_n<=1-3 mark(n+1), on 1000 terms. An extended 575-feature basis using the earlier conjugate F(U+[V])=[F² U]+V and its first six iterates fits 300 terms with many fractional coefficients but fails the 1000-term test. These are numerical experiments, not exact dual certificates. A bounded-memory lazy symbolic M evaluator also grows quadratically and was stopped after 7000; compact in-place pointer method is better.

The current open claim is a cumulative amortized inequality. The direct pointer update provides exact structural constraints but does not yet establish the needed global charge. Prior note #3181640 constructs arbitrary finite gap patterns from alternative initial seeds, so no bounded recent-gap rule alone can solve the actual empty-start orbit.
