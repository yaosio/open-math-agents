# Robust three-colorable sparse-host theorem with linear deletions

Ordinary proof. Let a connected n-vertex guest G have at most 2n+1 edges, and let a triangle-free three-colorable red graph have N=2n−1−h vertices, with h≥0 and maximum red degree D satisfying
$$
3D+2h\le n-2.
$$
Then for all sufficiently large n, G embeds in the blue complement. In particular, an original maximal host of order 2n−1 may have arbitrarily large degree on a *linear* exceptional set of h vertices, provided deleting them leaves red max degree satisfying the inequality. This is not the full R3.H2.

Choose A=ceil(N/3) independent host vertices. Put M=N−A. The inequality implies h≤(n−2)/2, A≥ceil(n/2), M−D≥n (since A≤(N+2)/3), and D/M≤1/4 for all n under consideration. We use edge-contraction induction on a connected guest J of order s≤n and e(J)≤n+s+1.

If s≤A, embed it in the blue clique. Otherwise use the standard single-end unfolding for a degree at most 3 and the two-end unfolding for an edge whose endpoints both have degree≤4: in each case the sufficient bound s+3D+1≤N follows from 3D+2h≤n−2.

Min degree≥6 is impossible: 6s≤2(n+s+1) would imply s≤(n+1)/2, contradicting s>A≥ceil(n/2). We handle the two remaining cases using the weighted matching argument of H2-MATCHING.md, generalized as follows.

**Generalized matching lemma.** Suppose L is an independent set of ℓ guest vertices all of degree j, and k=s−A>0, with ℓ≥k. Embed all the other guest vertices injectively and uniformly into the blue A-clique. For each low vertex, weight every compatible candidate edge to outside by 1/(M−d_1) where d_1 is the first neighbor image's red degree into the outside. Row sums ≤1 and column sums ≤ℓ/(M−D)≤1. As in H2-MATCHING.md, choose first neighbor image uniformly, then a random blue outside neighbor, and then the other j−1 distinct neighbor images. The expected red fraction under the weighted distribution is at most D/M. Expected row weight is at least
$$
(1-A D/((A-j+1)M))_+^{j-1}.
$$
For j=4 this is eventually strictly greater than 2/5 (limit lower bound (3/4)^3=27/64); for j=5 it is eventually strictly greater than 1/4 (limit lower bound (3/4)^4=81/256). This convergence is uniform in h because A≥n/2. If expected total weight >k−1, König's theorem supplies a matching of size≥k, giving the embedding.

**Min degree four.** If two degree-four vertices are adjacent, covered above. Otherwise degree-four set L is independent and the sum of degrees gives ℓ≥3s−2n−2≥3k−h−3. If s+4D≤N, standard single-end unfolding suffices. Otherwise s≥N−4D+1 and
$$
k\ge N-4D+1-(N+2)/3\ge(7+6h)/3,
$$
so k≥2h+3. Thus ℓ≥(5k−3)/2>(5/2)(k−1) and ℓ≥k. The j=4 matching lower bound >2/5, times ℓ, exceeds k−1.

**Min degree five.** Then s≤(2n+2)/3 from the degree budget. If an edge joins two degree-five vertices, two-end unfolding applies because s+4D+1≤2n−1−8h/3≤N. Otherwise the degree-five set L is independent; higher degrees≥6, giving ℓ≥4s−2n−2≥4k−2 (using A≥ceil(n/2)). Hence ℓ≥k and ℓ>4(k−1); the j=5 matching bound >1/4 suffices.

All possible contracted guests extend; induction proves the claim. The theorem tolerates a genuine linear exceptional set, unlike the original 6h≤D, 100D≤n criterion. It does **not** prove that every high-degree H2 host has a suitable induced remainder. The high-degree obstruction H2-HIGH-DEGREE-OBSTRUCTION.md rules out deleting only o(n) vertices in general; this result addresses the wider deletion allowance, but maximal completions may still violate the new hypothesis.
