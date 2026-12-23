import ThreeRowReveal
import ThreeRowSaturationSplit
import EvenPerfectTriple
namespace RankThreePaidBlock
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open CyclicBlockWalk RankTwoSaturation ThreeRowReveal ThreeRowSaturationSplit
set_option maxHeartbeats 12000000

theorem row_pos {p e:ℕ} (hp:2≤p) (he:0<e):0<row p e:=lt_trans zero_lt_one (row_gt_one hp he)
theorem sat_pos {p:ℕ} (hp:2≤p):0<sat p:=lt_of_lt_of_le zero_lt_one (sat_bounds hp).1

theorem pair_strict {p r a b:ℕ} (hp:2≤p) (hr:2≤r) (_ha:0<a) (hb:0<b):
    row p a*row r b<sat p*sat r:=
  (mul_lt_mul_of_pos_right (row_lt_sat hp) (row_pos hr hb)).trans_le
    (mul_le_mul_of_nonneg_left (row_lt_sat hr).le (sat_pos hp).le)

theorem triple_strict {p r s a b c:ℕ} (hp:2≤p) (hr:2≤r) (hs:2≤s) (ha:0<a) (hb:0<b) (hc:0<c):
    row p a*row r b*row s c<sat p*sat r*sat s:=
  (mul_lt_mul_of_pos_right (pair_strict hp hr ha hb) (row_pos hs hc)).trans_le
    (mul_le_mul_of_nonneg_left (row_lt_sat hs).le (mul_pos (sat_pos hp) (sat_pos hr)).le)

theorem cancel_middle {A B C X Y:ℚ} (hB:0<B) (h:A*B*C=X*B*Y):A*C=X*Y:=by
  apply mul_right_cancel₀ hB.ne'
  linear_combination h

/-- Any unresolved approximation equality on an ordered triple
either exposes an even perfect pair or exactly the two classified
triperfect blocks. Odd unresolved rows cannot satisfy equality. -/
theorem classify_approx {p r s a b c C:ℕ}
    (hp:p.Prime) (hr:r.Prime) (hs:s.Prime) (hpr:p<r) (hrs:r<s)
    (ha:0<a) (hb:0<b) (hc:0<c) (hC:2≤C)
    (hEq:row p a*row r b*row s c=ap p a C*ap r b C*ap s c C):
    (p^(a+1)≤C∧r^(b+1)≤C∧s^(c+1)≤C) ∨
    (p=2 ∧ (row p a*row r b=sat 2 ∨ row p a*row s c=sat 2 ∨
       p^a*r^b*s^c=120 ∨ p^a*r^b*s^c=672)):=by
  classical
  by_cases hFull:p^(a+1)≤C∧r^(b+1)≤C∧s^(c+1)≤C
  · exact Or.inl hFull
  right
  let S:Finset ℕ:={p,r,s}
  let e:=fun z:ℕ=>if z=p then a else if z=r then b else c
  have hpS:p∈S:=by simp [S]
  have hrS:r∈S:=by simp [S]
  have hsS:s∈S:=by simp [S]
  have hEp:e p=a:=by simp [e]
  have hEr:e r=b:=by simp [e,ne_of_gt hpr]
  have hEs:e s=c:=by simp [e,ne_of_gt (hpr.trans hrs),ne_of_gt hrs]
  have hS:∀z∈S,z.Prime:=by
    intro z hz
    simp [S] at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  have he:∀z∈S,0<e z:=by
    intro z hz
    simp [S] at hz
    rcases hz with rfl|rfl|rfl
    · rwa [hEp]
    · rwa [hEr]
    · rwa [hEs]
  have hN:p∉({r,s}:Finset ℕ):=by simp [ne_of_lt hpr,ne_of_lt (hpr.trans hrs)]
  have hSet:(∏z∈S,row z (e z))=∏z∈S,ap z (e z) C:=by
    unfold S
    rw [prod_insert hN,prod_pair (ne_of_lt hrs),prod_insert hN,prod_pair (ne_of_lt hrs),hEp,hEr,hEs]
    simpa [mul_assoc] using hEq
  have hNot:known S e C≠S:=by
    intro hh
    have hpF:p∈known S e C:=hh.symm ▸ hpS
    have hrF:r∈known S e C:=hh.symm ▸ hrS
    have hsF:s∈known S e C:=hh.symm ▸ hsS
    exact hFull ⟨by simpa [hEp] using (mem_filter.mp hpF).2,by simpa [hEr] using (mem_filter.mp hrF).2,by simpa [hEs] using (mem_filter.mp hsF).2⟩
  have h2:=binary_unresolved hS he hNot hSet
  obtain ⟨h2S,h2F⟩:=mem_sdiff.mp h2
  have hp2:p=2:=by
    simp [S] at h2S
    rcases h2S with h|h|h
    · exact h.symm
    · have hpN:=hp.two_le;omega
    · have hpN:=hp.two_le;omega
  refine ⟨hp2,?_⟩
  subst p
  have h2N:¬2^(a+1)≤C:=fun hh=>h2F (mem_filter.mpr ⟨hpS,by simpa [hEp] using hh⟩)
  rw [ap_base (by decide) h2N hC] at hEq
  by_cases hrF:r^(b+1)≤C
  · rw [ap_full hrF] at hEq
    by_cases hsF:s^(c+1)≤C
    · rw [ap_full hsF] at hEq
      have hh:row 2 a=sat 2:=mul_right_cancel₀ (mul_pos (row_pos hr.two_le hb) (row_pos hs.two_le hc)).ne' (by simpa only [mul_assoc] using hEq)
      exact False.elim ((ne_of_lt (row_lt_sat (by decide :2≤(2:ℕ)))) hh)
    by_cases hsB:s≤C
    · rw [ap_base hs.two_le hsF hsB] at hEq
      have hh:=cancel_middle (row_pos hr.two_le hb) hEq
      exact False.elim ((ne_of_lt (pair_strict (by decide :2≤(2:ℕ)) hs.two_le ha hc)) hh)
    · rw [ap_none hsF hsB,mul_one] at hEq
      have hh:row 2 a*row s c=sat 2:=cancel_middle (row_pos hr.two_le hb) (by simpa using hEq : row 2 a*row r b*row s c=sat 2*row r b*1) |>.trans (by simp)
      exact Or.inr (Or.inl hh)
  by_cases hsF:s^(c+1)≤C
  · have hsB:s≤C:=(Nat.le_self_pow (by omega :c+1≠0) s).trans hsF
    have hrB:r≤C:=hrs.le.trans hsB
    rw [ap_full hsF,ap_base hr.two_le hrF hrB] at hEq
    have hh:=mul_right_cancel₀ (row_pos hs.two_le hc).ne' hEq
    exact False.elim ((ne_of_lt (pair_strict (by decide :2≤(2:ℕ)) hr.two_le ha hb)) hh)
  by_cases hrB:r≤C
  · rw [ap_base hr.two_le hrF hrB] at hEq
    by_cases hsB:s≤C
    · rw [ap_base hs.two_le hsF hsB] at hEq
      exact False.elim ((ne_of_lt (triple_strict (by decide :2≤(2:ℕ)) hr.two_le hs.two_le ha hb hc)) hEq)
    · rw [ap_none hsF hsB,mul_one] at hEq
      exact Or.inr (Or.inr (RankThreeSaturationComplete.only_two_blocks hr hs (by omega) hrs ha hb hc hEq))
  · have hsB:¬s≤C:=fun h=>hrB (hrs.le.trans h)
    rw [ap_none hrF hrB,ap_none hsF hsB,mul_one,mul_one] at hEq
    exact False.elim (EvenPerfectTriple.no_even_perfect_triple hr hs (by omega) (by omega) hrs ha hb hc hEq)

theorem iter_pos (F i:ℕ):0< iter F i:=by
  cases i <;> simp [iter,next]
theorem iter_mono {F:ℕ} (hF:0<F):Monotone (iter F):=by
  apply monotone_nat_of_le_succ
  intro n
  exact next_mono hF (iter_pos F n)

theorem pair_perfect {r a b:ℕ} (hr:r.Prime) (hr2:r≠2)
    (h:row 2 a*row r b=sat 2):
    sig (2^a*r^b)=2*(2^a*r^b):=by
  have hC:(2:ℕ).Coprime r:=(Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2)
  rw [sigmul ((hC.pow_left _).pow_right _),gpow Nat.prime_two,gpow hr]
  have hR:(r:ℚ)≠0:=by exact_mod_cast hr.ne_zero
  have hh:(G 2 (a+1):ℚ)*(G r (b+1):ℚ)=2*((2:ℚ)^a*(r:ℚ)^b):=by
    unfold row sat at h
    field_simp at h
    linear_combination h
  exact_mod_cast hh

/-- An explicit size bound for three-row paid blocks, except an
even-perfect pair which can be removed from any odd complement. -/
def cap3 (F:ℕ):ℕ:=max ((iter F 6)^3) 672

theorem row_bound {F Z p r s a b c:ℕ} (hF:0<F) (hZ:0<Z)
    (hp:p.Prime) (hr:r.Prime) (hs:s.Prime) (hpr:p<r) (hrs:r<s)
    (ha:0<a) (hb:0<b) (hc:0<c) (hEq:(Z:ℚ)/F=row p a*row r b*row s c):
    p^a*r^b*s^c≤cap3 F ∨
      ∃K J:ℕ,1<K∧0<J∧2∣K∧K.Coprime J∧J.Coprime 2∧J.primeFactors.card=1∧
        p^a*r^b*s^c=K*J∧sig K=2*K:=by
  have hCap:∀C:ℕ,C≤ iter F 6→p^(a+1)≤C∧r^(b+1)≤C∧s^(c+1)≤C→p^a*r^b*s^c≤cap3 F:=by
    intro C hC hP
    unfold cap3
    apply le_max_of_le_left
    have hpB:0<p:=hp.pos
    have hrB:0<r:=hr.pos
    have hsB:0<s:=hs.pos
    have h1:=((Nat.pow_le_pow_right hpB (by omega :a≤a+1)).trans hP.1).trans hC
    have h2:=((Nat.pow_le_pow_right hrB (by omega :b≤b+1)).trans hP.2.1).trans hC
    have h3:=((Nat.pow_le_pow_right hsB (by omega :c≤c+1)).trans hP.2.2).trans hC
    simpa [pow_succ,pow_two,mul_assoc] using Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  rcases bound_or_saturation hF hZ hp.two_le hr.two_le hs.two_le ha hb hc hEq with hBound|⟨i,hi,hSat⟩
  · exact Or.inl (hCap _ le_rfl hBound)
  have hC:2≤ iter F i:=by have hh:=iter_mono hF (Nat.zero_le i);exact hh
  rcases classify_approx hp hr hs hpr hrs ha hb hc hC (hEq.symm.trans hSat) with hBound|⟨hp2,hPair⟩
  · exact Or.inl (hCap _ (iter_mono hF hi.le) hBound)
  subst p
  have hr2:r≠2:=by omega
  have hs2:s≠2:=by omega
  rcases hPair with hR|hS|h120|h672
  · right
    have hKR:(2^a*r^b:ℕ).Coprime (s^c):=(((Nat.coprime_primes Nat.prime_two hs).mpr (by omega)).pow_left a |>.pow_right c).mul_left (((Nat.coprime_primes hr hs).mpr (ne_of_lt hrs)).pow_left b |>.pow_right c)
    refine ⟨2^a*r^b,s^c,?_,pow_pos hs.pos _,(dvd_pow_self 2 ha.ne').trans (dvd_mul_right _ _),hKR,((Nat.coprime_primes hs Nat.prime_two).mpr hs2).pow_left _,?_,rfl,pair_perfect hr hr2 hR⟩
    · have hh:2≤2^a:=Nat.le_self_pow ha.ne' _;have hpos:0<r^b:=pow_pos hr.pos _;nlinarith
    · rw [Nat.primeFactors_pow s hc.ne',Nat.Prime.primeFactors hs,card_singleton]
  · right
    have hKR:(2^a*s^c:ℕ).Coprime (r^b):=(((Nat.coprime_primes Nat.prime_two hr).mpr (by omega)).pow_left a |>.pow_right b).mul_left (((Nat.coprime_primes hs hr).mpr (ne_of_gt hrs)).pow_left c |>.pow_right b)
    refine ⟨2^a*s^c,r^b,?_,pow_pos hr.pos _,(dvd_pow_self 2 ha.ne').trans (dvd_mul_right _ _),hKR,((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_left _,?_,by ring,pair_perfect hs hs2 hS⟩
    · have hh:2≤2^a:=Nat.le_self_pow ha.ne' _;have hpos:0<s^c:=pow_pos hs.pos _;nlinarith
    · rw [Nat.primeFactors_pow r hb.ne',Nat.Prime.primeFactors hr,card_singleton]
  · left;rw [h120];exact (by decide :120≤672).trans (le_max_right _ _)
  · left;rw [h672];exact le_max_right _ _

#print axioms classify_approx
#print axioms row_bound
end RankThreePaidBlock
