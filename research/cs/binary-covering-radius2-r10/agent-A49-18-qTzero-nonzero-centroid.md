# A49 18/31 cut impossible when odd side q_T=0 and even side centroid nonzero, conditional cap13

Ordinary exact proof, no search or Lean. Assume global spectral cap13 (established once cuts16/33 and17/32 eliminated). Let B18,T31 be two hyperplane fibers of hypothetical A49 difference basis, in H=F2^9. Let s=XOR B nonzero. Independently translate T by its XOR so XOR T=0 (preserves difference coverage: cross sums translated, internal unchanged, absolute-spectral cap unchanged). Suppose q_T=wt_T/2 mod2 identically0. For all nontrivial characters, That=y≡31 mod8=7; cap13 yields y∈{-9,-1,7}. Write cross convolution B*T=J+e, e≥0, total46. Put T'=T+δ0 as multiplicity multiset size32, and H' = H/<s> dimension8. Denote projections by b,t,e' for B,T',e, and F=e'+b. Then F=b*t−2J nonnegative mass64.

For λ∈H'* nontrivial, x=Bhat≡2 mod4 (since λ annihilates centroid s), and max(|x+y|,|x−y|)=|x|+|y|≤13. T'hat=y+1∈{-8,0,8}, so Fhat=x(y+1)∈{0,±16,±48}. In particular F support affinely spans H' (otherwise nontrivial coeff ±64). The affine evaluation code on F's 64 positions is triply even, dimension9, weights in {0,8,24,32,40,56,64}. Coordinates repeated according to multiplicities.

## 1. Low-weight simplex and exact norms

Weight8 words form a binary linear simplex subcode S (including zero): two distinct low words have intersection divisible4 (triply-even pair weights), disjoint would give forbidden weight16, so intersect4, sum weight8. Let dimension d, z=2^d−1 count weight8 words, exactly #nontrivial characters with |Fhat|48. Each low word restricts to exactly 6 B positions, because |Fhat|48 forces |x|6, hence B's mass on that hyperplane is6 or12, and F≥b with low mass8 excludes12. Restriction to B is injective on S, and a constant-weight6 linear code of dimension d requires 2^(d−1) divide6 (Fourier inversion of constant nonzero weight code; each nonzero column pattern has equal multiplicity 6/2^(d−1)). Thus d≤2, z∈{0,1,3}.

Write a=m_B(s), b0=m_T(s), δ=[0∈T], ε=[s∈T]. To avoid notation conflict b0 is pair count, not the projected B function. On annihilator of s, Parseval for T' gives Σ That'^2 =256(32+2δ+2b0+2ε), since equality projection combines paired elements along s. Subtract trivial coefficient1024 and divide64, so #nontrivial T'hat nonzero is N=112+8δ+8b0+8ε. Bhat≡2 mod4 never zero there. Hence

    Σ F² = (4096+256(N−z)+2304z)/256
          =128+8δ+8ε+8b0+8z.

For λ∈ann(s) nontrivial, e'hat=xy. Identity

    x²y² = x²+4y²−4+(x²−4)(y²−1)

with x²≥4,y²≥1. The first three terms, plus trivial excess coefficient46², give by Parseval

    Σ (e')² ≥130+2a+8b0.

Crucially the remaining penalty is exact here. Nonzero penalty requires |x|≥6 and |y|≥3. As y∈{-9,-1,7}, spectral cap13 allows only |x|6,y7, exactly the |Fhat|48 case. Each such character contributes (36−4)(49−1)/256=6 to Parseval. Thus

    Σ (e')² =130+2a+8b0+6z.

Also Σ b²=18+2a, because projecting along s turns each internal s-pair into doubled location. F=e'+b gives

    2Σ e'b = −20+8δ+8ε+2z−4a ≥0.

Since z≤3, this forces z=3, d=2, a=0, δ=ε=1 (all other options yield negative RHS). In particular B projects injectively to H' and T contains both0,s. Furthermore Σ e'b=1, although the final contradiction needs only d=2,a=0.

## 2. The three small affine planes coincide in direction

Choose independent generators of S, its two weight8 affine codewords. Their linear parts are independent: nonzero, and if equal the words differ by constant and are complements of unequal weights8,56. Translate projected B and F together (preserving B*T'=J+F in same translated coordinates) so both affine words become linear. Their three nonzero linear combinations cut quotient H'/L ≅F2², L dimension6. Index quotient labels i=0,1,2,3; choose linear complement and write each projected point as (x∈L,i).

Every nonzero low character has F weight8, B weight6. Therefore F's quotient masses are52 at0 and4 at each i≠0 (three distinct nonzero classes by solving three half-sum equations). B masses similarly9,3,3,3. For a nonzero low character Fhat=48 and x=Bhat=6, so T'hat=8. Thus T' masses14,6,6,6. The added δ0 is in class0; all three nonzero T classes have total mass6, unchanged from T.

Each nonzero class i is the intersection of supports of two low words in S. Every restriction of an affine evaluation word to that class has even weight: triply-even code implies every triple intersection even. To prove this use inclusion-exclusion weight identity for c1+c2+c3, all weights multiples8, pair intersections multiples4, so 4 times triple intersection divisible8. Thus F_i, a mass4 multiset in affine L-coordinate, has all affine evaluation weights even. Its Fourier coefficients are 0 or±4. Consequently it is uniform on an affine subspace (characters with absolute mass4 are precisely those constant on support, all other coeff zero, Fourier inversion gives uniform). B_i injective of size3 and F_i≥B_i, so support size≥3 and divides4; hence each F_i is indicator of an affine2-plane. B_i omits exactly one point.

Fix any nontrivial λ∈L*: each of four extensions of λ to H' is outside S's low-character span, so Fhat at each extension in {0,±16}. By 4-point Hadamard transform on quotient labels, these extension values are Hadamard sums of F_i hat(λ). Inverse transform forces each F_i hat multiple4. Divide four components by4: their four Hadamard sums are divisible4, so differences of these sums show the last three components have equal parity (e.g. 2(a1+a3) divisible4 etc). For i≠0 each component divided4 is 0 or±1. Thus those three plane Fourier coefficients are either all zero or all nonzero. The nonzero Fourier support of an affine plane is exactly annihilator of its direction subspace. Since nontrivial supports agree, all three affine2plane directions coincide, call this common U⊂L dimension2.

## 3. Parity contradiction on three T6 classes

Choose any λ∈L* nontrivial on U. All F_i hat(λ)=0 for i≠0. Thus four Fhat extension values are identical c=F0hat(λ) ∈{0,±16}. At each nonzero quotient class, B_i=F_i minus one point, so B_i hat(λ)=±1.

For each of the four extensions λ+r, use Fhat=x*T'hat with x=Bhat≡2 mod4 nonzero, and T'hat∈{0,±8}. If c=0, all four T'hat=0. Hence their inverse Hadamard T_i hat(λ)=0. If c≠0, all T'hat magnitude8 and Bhat magnitude2, so T'hat=(c/4)Bhat (because Bhat²=4). Inverse Hadamard gives T_i hat(λ)=(c/4)B_i hat(λ) for all classes, in particular magnitude4 at each i≠0.

Thus for every λ nontrivial on U, the three projected T_i multiset fibers, each of size6, have Walsh 0 or±4. This implies λ(XOR of projected T_i)=(6−T_i hat(λ))/2 mod2=1. Fix any i≠0. Choose λ,μ with different nonzero restrictions to U, so λ+μ also nontrivial there. All three must evaluate1 on centroid of T_i, contradicting linearity.

Thus q_T=0 and s_B≠0 cannot occur under cap13. No unverified finite enumeration or code classification used.
