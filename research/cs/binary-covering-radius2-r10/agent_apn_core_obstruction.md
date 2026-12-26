# Near-full cubic APN graph cannot be a core of a 50-point difference basis

Let G=F₃₂×F₃₂ additively and B={(x,x³):x∈F₃₂}. For a≠0 the pair sums of B with first coordinate a have second coordinate
x³+(x+a)³=a³+a²x+ax².
After division by a³ this is 1+u+u², with u=x/a. The map u↦u²+u has kernel {0,1} and image the trace-zero hyperplane. Since absolute trace(1)=1 in odd degree5, the 16 reachable second coordinates satisfy Tr(d/a³)=1, each with exactly one unordered pair. All 31 nonzero vertical vectors are absent. Thus B+B has 496 nonzero vectors, and 527 nonzero holes.

Any outside p=(z,z³+δ), δ≠0, gives exactly 17 of the 527 holes through p+B: the vertical hole δ, and one for each nonzero a with Tr(δ/a³)=1. Indeed the added δ toggles the trace condition. Cubing permutes F₃₂* (gcd(3,31)=1); hence as a ranges over its 31 elements, δ/a³ does too, and exactly16 have trace1. This proves the count.

A 50-point covering set containing ≥31 points of B has at most19 other points. The 527 holes of full B must be covered by their pair sums with retained B, at most 17 per point, or among the other points, so at most 19·17+C(19,2)=494, contradiction. Thus any 50-point difference basis, even under affine equivalence, retains at most30 points of the cubic APN graph. For 30 retained points and 20 outsiders, the same budget is 530, only three surplus. Every lost cross-incidence caused by a deleted B point, every outsider pair already covered by B+B, and every duplicate representation of a missing vector across these contributions consumes one of those three surplus. This leaves a highly restricted exact CSP if one wants to investigate the 30-core case. No solution or stronger bound is claimed there.
