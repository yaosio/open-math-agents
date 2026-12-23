# Absolute bounds for jointly paid cyclic blocks

Let F,K≥1. Start R=1,Z=F. Append coprime H>1 with at most K prime factors and D(H)|Z, update Z'=Zσ(H)/H. H can contain arbitrary internal credit cycles; only the whole debt must be funded. Every Z′ is integral and strictly larger. If all r|H exceed K(Z+1), set M=K(Z+1)+1. Then σ(H)/H≤(M/(M−1))^K≤M/(M−K)<(Z+1)/Z, contradiction. The second inequality follows by induction: M/(M−k)·M/(M−1)≤M/(M−k−1). Thus every block contains a distinct anchor prime ≤K(Z_final+1). Consequently N≤K(Z+1), total distinct rank≤K²(Z+1).

For M distinct odd prime bases, the squared abundancy product is bounded by 2M+1: use (r/(r−1))²≤r/(r−2) and maximize over the smallest M odd integer bases, yielding telescoping product 2M+1. A binary row, if present, contributes squared factor≤4. Whole residual satisfies Z²≤4F²(2K²(Z+1)+1)≤4F²(4K²+1)Z. Thus Z≤4(4K²+1)F², and rank≤K²(4(4K²+1)F²+1).

Given any finite paid bank with SCC rank at most K, a topological SCC ordering has no backward credit: first H coprime the numerator of all later T; H*T|Fσ(H*T), hence H|Fσ(H) after cancellation, i.e. D(H)|F. Exact residual pays the tail. Iterate. Therefore these bounds apply to ANY exact witness of n with SCC rank≤K by F=n. The result bounds total rank without assuming a bound on the number of SCCs, including arbitrarily powered genuine cycles. A bound on binary exponent (or odd witness) permits the existing OddRankDecision theorem; even unbounded binary remains a separate challenge.

Checked source hierarchy: OddRankSquaredBound, PaidBlockAnchor, BoundedBlockBudget, CyclicBlockWalk, CyclicRankBound, SCCRankBound. All use only standard axioms. This is a complete structural bound, not a theorem guaranteeing witness existence.
