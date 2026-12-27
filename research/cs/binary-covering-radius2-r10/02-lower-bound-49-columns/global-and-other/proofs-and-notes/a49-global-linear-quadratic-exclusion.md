# A49 under global cap13 cannot have linear quadratic phase

This excludes both centroid cases when q(t)=wt_A(t)/2 mod2 has polar rank0. Normalize the centroid of odd A49 to zero, so W_A≡1 mod4 and q=1 exactly for W_A∈{-11,-3,5,13}. The identically zero q case implies cap9 and is already excluded. We handle nonzero linear q.

Then q(t)=t(g) for some nonzero g. Put Q=F2^10/<g>, of size512; identify the annihilator of g with Q*. Fix a complementary character u with u(g)=1. Decompose A into its unsigned occupancy p and signed occupancy f on Q (sign from u). Thus W_A on q0 is p-hat and on q1 is f-hat. Write A'=1_A−δ0, p'=p−δ0, f'=f−δ0. W'=W_A−1 has nontrivial values 0,±8 on the radical q0, and ±4,±12 on the other coset q1; p' total48, including when signed. For any nonzero quotient difference d, let m(d) be the total number of unordered A pairs projecting to d, r(d) the signed number (difference of pair counts at the two lifts). Then
  p*p(d)=2m(d), f*f(d)=2r(d).
Coverage of both lifts gives m≥2 and |r|≤m−2. If using A' instead and A contains0, the same inequalities are needed only where deleting0 cannot remove a pair of that quotient shift.

## Repeated-column exclusion for positive p'

Whenever p' is nonnegative, its 48-position affine evaluation code over Q has dimension10, since its nontrivial Walsh magnitudes≤8 preclude any affine annihilator. Its nonzero weights are 20,24,28,48. If two positions have the same projected point, their generator columns coincide. Shorten on both jointly (one independent linear constraint): obtain length46 dimension9 and min distance≥20, weights only20,24,28. The Griesmer bound excludes distance21 at length46 dimension9. The unique binary [46,9,20] code has eight weight32 words, contradiction. Primary source: Sascha Kurz, *The [46,9,20]_2 code is unique*, Lemma3.2's enumerator and Theorem3.3, https://arxiv.org/abs/1906.02621 (published https://www.aimsciences.org/article/doi/10.3934/amc.2020074). Therefore p' is always binary when nonnegative.

## Centroid present

Here A' is the 48-point subset after removing0. Binary p' means no pair of A' difference g. Since A covers g, g belongs to A' and projects to0. Thus p' is indicator of a 48-set P⊂Q containing0, and f' is ±1 on P. For q not in P the two physical lifted differences must already be covered by A' (adding0 only contributes differences projecting to P).

By Parseval and first moment at the origin, p' nontrivial spectrum has counts (n0,n−8,n+8)=(163,145,203). For example ∑p'^2=48 ⇒ n−8+n+8=(512*48−48²)/64=348; p'(0)=1 ⇒ n+8−n−8=(512−48)/8=58. For f', ∑f'^2=48, and all512 frequencies have magnitudes4 or12. The count of magnitude12 is (512*48−512*16)/128=128, others384.

Let m,r denote unsigned/signed A' unordered pair counts for nonzero Q shifts. Parseval for the autocorrelations gives
  Σ m² = [(48⁴+348*8⁴)/512−48²]/4 =2712,
  Σ r² = [(128*12⁴+384*4⁴)/512−48²]/4 =768.
Additionally
  Σ_{d∈P\{0}}m(d) = [(48³+58*8³)/512−48]/2 =113.
Indeed the convolution p'*p'*p' at0 counts triples, and the zero-shift contribution is48 because P contains0. Total Σm=choose(48,2)=1128; outside P sum1015 over464 shifts. There |r|≤m−2, while inside P merely |r|≤m. Thus
  Σ r² ≤2712−4*1015+4*464=508<768.
Contradiction.

## Centroid absent

If g belongs to A, p' projection cancels at0 and has nonnegative mass48, so the repeated-column exclusion forces p' binary. Since no A-point projects to0 except g, and every other projected fibre now also singleton at most, A has no g pair. Contradiction.

Otherwise g and0 are both absent. Then p(0)=f(0)=0, p'(0)=f'(0)=−1. Let d=m_A(g). Unsigned/signed occupancy norms are respectively49+2d and49−2d (each double fibre adds2 to the first and subtracts2 from the second compared to total49). Hence norms of p',f' are50+2d and50−2d. From Parseval and first moment the radical p' nontrivial counts for (0,−8,+8) are
  147−16d, 217+8d, 147+8d.
The other coset f' has magnitude12 count b=136−8d from Parseval. Put a=# of +12 coefficients. Its signed counts for (−12,+12,−4,+4) are
  b−a, a, 48+16d+3a, 328−8d−3a,
since the sum of its 512 coefficients equals 512*f'(0)=−512.

Now use actual A occupancies p,f (their spectra are p',f' shifted by+1). The exact fourth moments yield
  Σ m² = [ (49⁴+(147−16d)*1⁴+(217+8d)*(-7)⁴+(147+8d)*9⁴)/512 −(49+2d)² ]/4
        =2940−14d−d²,
  Σ r² = [ ((b−a)*(-11)⁴+a*13⁴+(48+16d+3a)*(-3)⁴+(328−8d−3a)*5⁴)/512 −(49−2d)² ]/4
        =474+6a−10d−d².
Total Σm=choose(49,2)−d=1176−d. All511 nonzero quotient shifts require both lifts, so
  Σr² ≤ Σm²−4Σm+4*511=280−10d−d².
But the actual formula exceeds this by194+6a>0, contradiction.

Therefore nonzero linear q impossible in both cases. Together with cap9 exclusion if q=0, every A49 under cap13 must have polar rank at least2. This proof uses only exact elementary Fourier identities except the cited independent code classification.
