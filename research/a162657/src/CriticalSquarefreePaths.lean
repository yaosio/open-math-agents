import DenominatorDeletion
namespace CriticalSquarefreePaths
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset ThresholdDeletion DenominatorDeletion
open scoped BigOperators
set_option maxHeartbeats 12000000
set_option linter.unnecessarySeqFocus false

def irreducible (Q T:Finset ℕ) (a t:ℕ→ℕ):Prop:=
  ∀ U:Finset ℕ,U.Nonempty→U⊆Q→Disjoint U T→Den (PowProd (Q\U) a)≠PowProd T t

theorem critical_successor {Q T:Finset ℕ} (hQ:PrimeSet Q) (hT:T⊆Q)
    (a t:ℕ→ℕ) (ht:∀p∈T,0<t p) (hD:Den (PowProd Q a)=PowProd T t)
    (hMin:irreducible Q T a t) {r:ℕ} (hr:r∈Q) (hrT:r∉T):
    ∃p∈Q,p≠r ∧ slack Q T a p<weight a r p:=by
  classical
  have hU:{r}⊆Q:=singleton_subset_iff.mpr hr
  have hDis:Disjoint ({r}:Finset ℕ) T:=disjoint_left.mpr (by intro p hp;have he:=mem_singleton.mp hp;simpa [he] using hrT)
  have hNot:¬stable Q (weight a) (slack Q T a) {r}:=fun h=>hMin {r} (singleton_nonempty _) hU hDis
    ((deletion_iff hQ hT hU hDis a t ht hD).mpr h)
  by_contra! h
  apply hNot
  intro p hp hpR
  have hne:p≠r:=by simpa using hpR
  simpa [loss] using h p hp hne

/-- A critical edge into a squarefree auxiliary carries ALL the incoming
credit at that auxiliary, not merely a positive contribution. -/
theorem unique_credit {Q T:Finset ℕ} (a:ℕ→ℕ)
    {r p:ℕ} (hr:r∈Q) (hpT:p∉T) (ha:a p=1)
    (hCrit:slack Q T a p<weight a r p):loss (weight a) Q p=weight a r p:=by
  have hW:weight a r p≤loss (weight a) Q p:=by
    have h:=loss_mono (w:=weight a) (singleton_subset_iff.mpr hr) p
    simpa [loss] using h
  simp [slack,hpT,ha] at hCrit
  omega

/-- In a squarefree auxiliary part with all target primes >3, any
auxiliary 2 or 3 can be stripped as a whole small-prime coalition. -/
theorem no_small_helpers {Q T:Finset ℕ} (hQ:PrimeSet Q) (hT:T⊆Q)
    (a t:ℕ→ℕ) (ht:∀p∈T,0<t p) (hLarge:∀p∈T,3<p)
    (hSq:∀p∈Q,p∉T→a p=1) (hD:Den (PowProd Q a)=PowProd T t)
    (hMin:irreducible Q T a t) :∀r∈Q,3<r:=by
  classical
  intro r hr
  by_contra! hsmall
  let U:=Q.filter (fun p=>p≤3)
  have hU:U⊆Q:=filter_subset _ _
  have hN:U.Nonempty:=⟨r,mem_filter.mpr ⟨hr,hsmall⟩⟩
  have hDis:Disjoint U T:=disjoint_left.mpr (by intro p hp ht;have h:= (mem_filter.mp hp).2;have h':=hLarge p ht;omega)
  apply hMin U hN hU hDis
  apply (deletion_iff hQ hT hU hDis a t ht hD).mpr
  intro p hp hn
  have hp3:3<p:=by by_contra! h;exact hn (mem_filter.mpr ⟨hp,h⟩)
  have hLoss:loss (weight a) U p=0:=by
    unfold loss
    apply sum_eq_zero
    intro q hq
    have ⟨hqQ,hq3⟩:=mem_filter.mp hq
    have hqT:q∉T:=fun h=>disjoint_left.mp hDis hq h
    rw [weight,hSq q hqQ hqT]
    have hqSmall:q=2∨q=3:=by have h:= (hQ q hqQ).two_le;omega
    rcases hqSmall with rfl|rfl
    · rw [show G 2 (1+1)=3 by decide]
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd=>by have hh:=Nat.le_of_dvd (by decide : 0<3) hd;omega)
    · rw [show G 3 (1+1)=4 by decide]
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd=>by have hh: p∣2:= (hQ p hp).dvd_of_dvd_pow (show p∣2^2 by simpa using hd);have hh':=Nat.le_of_dvd (by decide :0<2) hh;omega)
  rw [hLoss];exact Nat.zero_le _

/-- Directed targetward path of critical edges, with unique incoming
funding at every intermediate auxiliary. -/
inductive CriticalPath (Q T : Finset ℕ) (a : ℕ → ℕ) : ℕ → Prop
| target {p : ℕ} : (p ∈ T) → CriticalPath Q T a p
| edge {r p : ℕ} : (r ∈ Q) → (r ∉ T) → (p ∈ Q) → (p < r) →
    (slack Q T a p < weight a r p) →
    (p ∉ T → loss (weight a) Q p = weight a r p) → CriticalPath Q T a p → CriticalPath Q T a r

theorem all_paths {Q T:Finset ℕ} (hQ:PrimeSet Q) (hT:T⊆Q)
    (a t:ℕ→ℕ) (ht:∀p∈T,0<t p) (hLarge:∀p∈T,3<p)
    (hSq:∀p∈Q,p∉T→a p=1) (hD:Den (PowProd Q a)=PowProd T t)
    (hMin:irreducible Q T a t):∀r∈Q,CriticalPath Q T a r:=by
  have hSmall:=no_small_helpers hQ hT a t ht hLarge hSq hD hMin
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih=>
    intro hr
    by_cases hrT:r∈T
    · exact CriticalPath.target hrT
    · obtain ⟨p,hp,hne,hCrit⟩:=critical_successor hQ hT a t ht hD hMin hr hrT
      have hp3:=hSmall p hp
      have hr3:=hSmall r hr
      have hw:0<weight a r p:=by omega
      rw [weight,hSq r hr hrT,show G r (1+1)=r+1 by simp [G,Finset.sum_range_succ,add_comm]] at hw
      have hpD:p∣r+1:=( (hQ p hp).dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mpr (by exact hw)
      have hrOdd:=Nat.odd_iff.mp ((hQ r hr).odd_of_ne_two (by omega))
      have hpOdd:=Nat.odd_iff.mp ((hQ p hp).odd_of_ne_two (by omega))
      obtain ⟨k,hk⟩:=hpD
      have hk2:2≤k:=by
        by_contra! h
        have hk0:k=0∨k=1:=by omega
        rcases hk0 with rfl|rfl<;>simp at hk<;>omega
      have hh:=Nat.mul_le_mul_left p hk2
      rw [←hk] at hh
      have hlt:p<r:=by omega
      exact CriticalPath.edge hr hrT hp hlt hCrit (fun hn=>unique_credit a hr hn (hSq p hp hn) hCrit) (ih p hlt hp)
/-- The self-financing {2,3} squarefree component cannot occur as
an off-target block in a unitary-subset-minimal witness. -/
theorem no_binary_pair {Q T:Finset ℕ} (hQ:PrimeSet Q) (hT:T⊆Q)
    (a t:ℕ→ℕ) (ht:∀p∈T,0<t p) (hD:Den (PowProd Q a)=PowProd T t)
    (hMin:irreducible Q T a t) (h2:2∈Q) (h3:3∈Q) (h2T:2∉T) (h3T:3∉T)
    (ha2:a 2=1) (ha3:a 3=1):False:=by
  let U:Finset ℕ:={2,3}
  have hU:U⊆Q:=by intro p hp; simp [U] at hp;rcases hp with rfl|rfl;exact h2;exact h3
  have hDis:Disjoint U T:=by
    apply disjoint_left.mpr
    intro p hp htP
    simp [U] at hp
    rcases hp with rfl|rfl
    · exact h2T htP
    · exact h3T htP
  apply hMin U (by simp [U]) hU hDis
  apply (deletion_iff hQ hT hU hDis a t ht hD).mpr
  intro p hp hn
  have hp2:p≠2:=fun h=>hn (by simp [U,h])
  have hp3:p≠3:=fun h=>hn (by simp [U,h])
  have hLoss:loss (weight a) U p=0:=by
    unfold loss
    apply sum_eq_zero
    intro r hr
    simp [U] at hr
    rcases hr with rfl|rfl
    · rw [weight,ha2,show G 2 (1+1)=3 by decide]
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd=>hp3 ((Nat.prime_dvd_prime_iff_eq (hQ p hp) (by decide : Nat.Prime 3)).mp hd))
    · rw [weight,ha3,show G 3 (1+1)=4 by decide]
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd=>hp2 ((Nat.prime_dvd_prime_iff_eq (hQ p hp) Nat.prime_two).mp ((hQ p hp).dvd_of_dvd_pow (show p∣2^2 by simpa using hd))))
  rw [hLoss];exact Nat.zero_le _

def terminal (T:Finset ℕ) (a:ℕ→ℕ) (p:ℕ):Prop:=p∈T ∨ 1<a p

/-- Any mixed powered witness has squarefree critical chains ending
at a target prime or an actual powered auxiliary. The only possible
upward edge is 2->3, which then must be a terminal. -/
inductive MixedPath (Q T : Finset ℕ) (a : ℕ → ℕ) : ℕ → Prop
| terminal_at {p : ℕ} : terminal T a p → MixedPath Q T a p
| edge {r p : ℕ} : (r ∈ Q) → (¬terminal T a r) → (p ∈ Q) →
    (p < r ∨ (r=2 ∧ p=3 ∧ terminal T a p)) →
    (slack Q T a p < weight a r p) →
    (¬terminal T a p → loss (weight a) Q p = weight a r p) → MixedPath Q T a p → MixedPath Q T a r

theorem mixed_paths {Q T:Finset ℕ} (hQ:PrimeSet Q) (hT:T⊆Q)
    (a t:ℕ→ℕ) (ht:∀p∈T,0<t p) (hPos:∀p∈Q,0<a p)
    (hD:Den (PowProd Q a)=PowProd T t) (hMin:irreducible Q T a t):∀r∈Q,MixedPath Q T a r:=by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih=>
    intro hr
    by_cases hrT:terminal T a r
    · exact MixedPath.terminal_at hrT
    · have hrN:r∉T:=fun h=>hrT (Or.inl h)
      have haR:a r=1:=by have hp:=hPos r hr;have hn:¬1<a r:=fun h=>hrT (Or.inr h);omega
      obtain ⟨p,hp,hne,hCrit⟩:=critical_successor hQ hT a t ht hD hMin hr hrN
      have hw:0<weight a r p:=by omega
      rw [weight,haR,show G r (1+1)=r+1 by simp [G,Finset.sum_range_succ,add_comm]] at hw
      have hpD:p∣r+1:=((hQ p hp).dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mpr hw
      have hUnique:¬terminal T a p→loss (weight a) Q p=weight a r p:=by
        intro hn
        have haP:a p=1:=by have h1:=hPos p hp;have h2:¬1<a p:=fun h=>hn (Or.inr h);omega
        exact unique_credit a hr (fun h=>hn (Or.inl h)) haP hCrit
      by_cases h2:r=2
      · have hp3:p=3:=(Nat.prime_dvd_prime_iff_eq (hQ p hp) (by decide :Nat.Prime 3)).mp (by simpa [h2] using hpD)
        have hpT:terminal T a p:=by
          by_contra hn
          have haP:a p=1:=by have h1:=hPos p hp;have h2:¬1<a p:=fun h=>hn (Or.inr h);omega
          exact no_binary_pair hQ hT a t ht hD hMin (h2 ▸ hr) (hp3 ▸ hp) (h2 ▸ hrN) (hp3 ▸ (fun h=>hn (Or.inl h))) (h2 ▸ haR) (hp3 ▸ haP)
        exact MixedPath.edge hr hrT hp (Or.inr ⟨h2,hp3,hpT⟩) hCrit hUnique (MixedPath.terminal_at hpT)
      · have hrOdd:=Nat.odd_iff.mp ((hQ r hr).odd_of_ne_two h2)
        have hlt:p<r:=by
          by_cases hp2:p=2
          · have hh:2≤r:=(hQ r hr).two_le;omega
          · have hpOdd:=Nat.odd_iff.mp ((hQ p hp).odd_of_ne_two hp2)
            obtain ⟨k,hk⟩:=hpD
            have hk2:2≤k:=by
              by_contra! h
              have hk0:k=0∨k=1:=by omega
              rcases hk0 with rfl|rfl <;> simp at hk <;> omega
            have hh:=Nat.mul_le_mul_left p hk2
            rw [←hk] at hh
            omega
        exact MixedPath.edge hr hrT hp (Or.inl hlt) hCrit hUnique (ih p hlt hp)
/-- Each powered auxiliary of exponent a has at most a critical
incoming suppliers. Targets have capacity equal to their actual credit. -/
theorem critical_capacity {Q T:Finset ℕ} (a:ℕ→ℕ) (p:ℕ)
    (_ha:0<a p) (hPaid:p∉T→a p≤loss (weight a) Q p):
    (Q.filter (fun r=>slack Q T a p<weight a r p)).card≤
      if p∈T then loss (weight a) Q p else a p:=by
  let C:=Q.filter (fun r=>slack Q T a p<weight a r p)
  let V:=loss (weight a) Q p
  let S:=slack Q T a p
  have hSum:C.card*(S+1)≤V:=by
    calc
      _=∑ r∈C,(S+1):=by simp
      _≤∑ r∈C,weight a r p:=sum_le_sum (fun r hr=>Nat.succ_le_of_lt (mem_filter.mp hr).2)
      _≤V:=loss_mono (w:=weight a) (filter_subset _ _) p
  by_cases h:p∈T
  · simpa [C,V,S,slack,h] using hSum
  · rw [if_neg h];change C.card≤a p
    simp only [S,slack,if_neg h,←show V=loss (weight a) Q p by rfl] at hSum
    have hV:a p≤V:=hPaid h
    by_contra! hh
    have hCmp:(a p+1)*(V-a p+1)≤C.card*(V-a p+1):=Nat.mul_le_mul_right _ hh
    have hExpand:(a p+1)*(V-a p+1)= (a p+1)*(V-a p)+(a p+1):=by rw [Nat.mul_add,Nat.mul_one]
    have hFloor:V-a p≤(a p+1)*(V-a p):=Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
#print axioms critical_capacity
#print axioms mixed_paths
#print axioms critical_successor
#print axioms unique_credit
#print axioms all_paths
end CriticalSquarefreePaths
