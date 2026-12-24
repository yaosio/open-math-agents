import WeightedRankTwoPoset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
open scoped BigOperators
namespace WeightedRankTwo

/-- Merging the two smallest powers of two fits in the same capacity.
All other terms are multiples of the larger of the chosen powers. -/
theorem merge_capacity (a b q S:ℕ) (hab:a≤b) (hd:2^b∣S)
    (hcap:S+2^a+2^b≤2^q):
    S+2^(a+1)≤2^q ∧ S+2^(b+1)≤2^q:=by
  have habpow:=Nat.pow_le_pow_right (show 0<2 by decide) hab
  constructor
  · rw [pow_succ]
    omega
  · have hbound:2^b≤2^q:=(Nat.le_add_left (2^b) (S+2^a)).trans hcap
    have hq:b≤q:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hbound
    obtain ⟨s,hs⟩:=hd
    obtain ⟨t,ht⟩:=Nat.pow_dvd_pow 2 hq
    have ha:0<2^a:=Nat.pow_pos (by decide)
    rw [hs,ht] at hcap
    have hlt:2^b*(s+1)<2^b*t:=by rw [Nat.mul_succ];omega
    have hst:=Nat.lt_of_mul_lt_mul_left hlt
    have hle:2^b*(s+2)≤2^b*t:=Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add] at hle
    rw [pow_succ,hs,ht]
    exact hle

def exponent {α:Type} (B:Bank α) (r:α):ℕ:=B.children r+B.surcharge r

theorem pot_split {α:Type} [DecidableEq α] (B:Bank α) (x y:α)
    (hx:x∈B.roots) (hy:y∈B.roots) (hne:x≠y):
    let S:=∑ z∈(B.roots.erase y).erase x,term B z
    pot B=S+term B x+term B y ∧
    pot (duel B x y)=S+2*term B x ∧
    pot (duel B y x)=S+2*term B y:=by
  classical
  let R:=(B.roots.erase y).erase x
  let S:=∑ z∈R,term B z
  have hx':x∈B.roots.erase y:=Finset.mem_erase.mpr ⟨hne,hx⟩
  have hy':y∈B.roots.erase x:=Finset.mem_erase.mpr ⟨hne.symm,hy⟩
  have h1:=Finset.sum_erase_add B.roots (term B) hy
  have h2:=Finset.sum_erase_add (B.roots.erase y) (term B) hx'
  have h3:=Finset.sum_erase_add (B.roots.erase y) (term (duel B x y)) hx'
  have h4:=Finset.sum_erase_add (B.roots.erase x) (term (duel B y x)) hy'
  have heq1:∑ r∈R,term (duel B x y) r=S:=by
    apply Finset.sum_congr rfl
    intro r hr
    exact duel_term_other B x y r (Finset.mem_erase.mp hr).1
  have heq2:∑ r∈R,term (duel B y x) r=S:=by
    apply Finset.sum_congr rfl
    intro r hr
    exact duel_term_other B y x r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
  change pot B=S+term B x+term B y ∧ _=S+2*term B x ∧ _=S+2*term B y
  have hErase:(B.roots.erase x).erase y=R:=by
    ext z; simp [R,and_left_comm]
  rw [hErase] at h4
  change S+term B x=∑ z∈B.roots.erase y,term B z at h2
  change (∑ r∈R,term (duel B x y) r)+term (duel B x y) x=pot (duel B x y) at h3
  change (∑ r∈R,term (duel B y x) r)+term (duel B y x) y=pot (duel B y x) at h4
  rw [heq1,duel_term_winner] at h3
  rw [heq2,duel_term_winner] at h4
  exact ⟨by unfold pot;omega,h3.symm,h4.symm⟩

theorem duel_capacity {α:Type} [DecidableEq α] (B:Bank α) (x y:α) (q:ℕ)
    (hx:x∈B.roots) (hy:y∈B.roots) (hne:x≠y)
    (hxy:exponent B x≤exponent B y)
    (hmin:∀z∈(B.roots.erase y).erase x,exponent B y≤exponent B z)
    (hcap:pot B≤2^q):
    pot (duel B x y)≤2^q ∧ pot (duel B y x)≤2^q:=by
  let R:=(B.roots.erase y).erase x
  let S:=∑ r∈R,term B r
  have hd:2^(exponent B y)∣S:=by
    apply Finset.dvd_sum
    intro r hr
    exact Nat.pow_dvd_pow 2 (hmin r hr)
  obtain ⟨hP,hA,hB⟩:=pot_split B x y hx hy hne
  change pot B=S+2^(exponent B x)+2^(exponent B y) at hP
  change pot (duel B x y)=S+2*2^(exponent B x) at hA
  change pot (duel B y x)=S+2*2^(exponent B y) at hB
  rw [hP] at hcap
  obtain ⟨ha,hb⟩:=merge_capacity (exponent B x) (exponent B y) q S hxy hd hcap
  rw [pow_succ] at ha hb
  constructor <;> omega

#print axioms merge_capacity
#print axioms duel_capacity
end WeightedRankTwo

namespace WeightedRankTwo
open SelectionProjection

def minFold {n:ℕ} (i:Fin n) : List (Fin n)→Tree n
  | [] => .leaf i
  | j::L => .cmp i j (minFold i L) (minFold j L)

theorem minFold_spec {n:ℕ} (L:List (Fin n)) (i:Fin n) (v:Fin n→ℕ):
    (minFold i L).run v∈i::L ∧
    (∀j∈i::L,v ((minFold i L).run v)≤v j) ∧
    ((minFold i L).trace v).length=L.length:=by
  induction L generalizing i with
  | nil => simp [minFold,Tree.run,Tree.trace]
  | cons j L ih =>
    by_cases h:v i<v j
    · obtain ⟨hm,hMin,hLen⟩:=ih i
      simp only [minFold,Tree.run,Tree.trace,h,if_true,List.length_cons]
      refine ⟨?_,?_,by omega⟩
      · rcases List.mem_cons.mp hm with he|he
        · simp [he]
        · simp [he]
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact hMin _ (by simp)
        · rcases List.mem_cons.mp hz with rfl|hz
          · exact (hMin i (by simp)).trans (le_of_lt h)
          · exact hMin z (by simp [hz])
    · obtain ⟨hm,hMin,hLen⟩:=ih j
      simp only [minFold,Tree.run,Tree.trace,h,if_false,List.length_cons]
      refine ⟨List.mem_cons_of_mem _ hm,?_,by omega⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact (hMin j (by simp)).trans (le_of_not_gt h)
      · exact hMin z hz

theorem minTree {n:ℕ} (S:Finset (Fin n)) (hS:S.Nonempty):
    ∃t:Tree n,∀v:Fin n→ℕ, t.run v∈S ∧
      (∀j∈S,v (t.run v)≤v j)∧(t.trace v).length≤S.card-1:=by
  classical
  cases hL:S.toList with
  | nil =>
    obtain ⟨i,hi⟩:=hS
    have hm:i∈S.toList:=by simpa using hi
    rw [hL] at hm;simp at hm
  | cons i L =>
    refine ⟨minFold i L,?_⟩
    intro v
    obtain ⟨hm,hMin,hLen⟩:=minFold_spec L i v
    have hcard:S.card=L.length+1:=by
      rw [←Finset.length_toList,hL];rfl
    constructor
    · rw [←Finset.mem_toList,hL];exact hm
    constructor
    · intro j hj
      apply hMin
      have hh:j∈S.toList:=by simpa using hj
      rwa [hL] at hh
    · omega

/-- A finite partial order with a unique minimal root knows it is
smaller than every other key. -/
theorem unique_root_relation {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P]
    (hTrans:∀a b c,P a b→P b c→P a c) (hIrrefl:∀a,¬P a a)
    (r:Fin n) (hR:rootSet P={r}):
    ∀j:Fin n,j≠r→P r j:=by
  classical
  intro j hj
  by_contra hbad
  let S:=Finset.univ.filter fun z:Fin n=>z≠r∧¬P r z
  have hS:S.Nonempty:=⟨j,by simp [S,hj,hbad]⟩
  obtain ⟨z,hz,hmin⟩:=Finset.exists_min_image S (valuation P) hS
  have hzBad:z≠r∧¬P r z:=by simpa [S] using hz
  have hEmpty:pred P z=∅:=by
    ext x
    simp only [pred_mem,Finset.notMem_empty,iff_false]
    intro hx
    have hxNe:x≠r:=fun h=>hzBad.2 (h ▸ hx)
    have hxBad:¬P r x:=fun h=>hzBad.2 (hTrans _ _ _ h hx)
    have hxS:x∈S:=by simp [S,hxNe,hxBad]
    have hle:=hmin x hxS
    have hlt:=valuation_respects P hTrans hIrrefl x z hx
    omega
  have hm:z∈rootSet P:=(root_mem P z).mpr hEmpty
  rw [hR,Finset.mem_singleton] at hm
  exact hzBad.1 hm

theorem min_nonroot_child {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P]
    (hTrans:∀a b c,P a b→P b c→P a c) (hIrrefl:∀a,¬P a a)
    (hn:2≤n) (r:Fin n) (hR:rootSet P={r})
    (v:Fin n→ℕ) (hP:∀i j,P i j→v i<v j):
    ∃e:Fin n,e≠r∧e∈childSet P r∧(∀j,j≠r→v e≤v j):=by
  classical
  let S:=Finset.univ.erase r
  have hS:S.Nonempty:=by
    apply Finset.card_pos.mp
    have hh:(Finset.univ:Finset (Fin n)).card=n:=by simp
    have hcard:S.card=n-1:=by
      unfold S;rw [Finset.card_erase_of_mem (Finset.mem_univ r),hh]
    omega
  obtain ⟨e,he,hMin⟩:=Finset.exists_min_image S v hS
  have hne:e≠r:=(Finset.mem_erase.mp he).1
  have hPred:pred P e={r}:=by
    ext z;rw [pred_mem,Finset.mem_singleton]
    constructor
    · intro hz
      by_contra hzr
      have hZ:z∈S:=by simp [S,hzr]
      have hle:=hMin z hZ
      have hlt:=hP z e hz
      omega
    · intro hz;subst z;exact unique_root_relation P hTrans hIrrefl r hR e hne
  exact ⟨e,hne,(child_mem P r e).mpr hPred,fun j hj=>hMin j (by simp [S,hj])⟩

def weightedUpperCorrect {n:ℕ} (t:Tree n) (P:Fin n→Fin n→Prop)
    (c:Fin n→ℕ) (b:ℕ):Prop:=
  rankOneCorrect t P ∧
  (∀v:Fin n→ℕ,Function.Injective v→(∀i j,P i j→v i<v j)→
    ∀r:Fin n,(∀j,j≠r→v r<v j)→(t.trace v).length+c r≤b)

theorem terminal_upper {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P]
    (hTrans:∀a b c,P a b→P b c→P a c) (hIrrefl:∀a,¬P a a)
    (hn:2≤n) (r:Fin n) (hR:rootSet P={r}) (c:Fin n→ℕ) (q:ℕ)
    (hcap:pot (posetBank P c)≤2^q):
    ∃t:Tree n,weightedUpperCorrect t P c (q-1):=by
  classical
  have hS:(childSet P r).Nonempty:=by
    obtain ⟨e,_,hm,_⟩:=min_nonroot_child P hTrans hIrrefl hn r hR (valuation P) (valuation_respects P hTrans hIrrefl)
    exact ⟨e,hm⟩
  obtain ⟨t,ht⟩:=minTree (childSet P r) hS
  refine ⟨t,?_,?_⟩
  · intro v hv hP
    obtain ⟨e,he,hem,hMin⟩:=min_nonroot_child P hTrans hIrrefl hn r hR v hP
    obtain ⟨htm,htmin,htlen⟩:=ht v
    have htne:t.run v≠r:=by
      intro hh
      have hpred:pred P r={r}:=(child_mem P r r).mp (hh ▸ htm)
      have hm:r∈pred P r:=by rw [hpred];simp
      exact hIrrefl r ((pred_mem P r r).mp hm)
    have hEq:t.run v=e:=hv (le_antisymm (htmin e hem) (hMin (t.run v) htne))
    have hRank:(Finset.univ.filter fun j=>v j<v e)={r}:=by
      ext j;simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · intro hj;by_contra hne;have hh:=hMin j hne;omega
      · intro hj;subst j;exact hP _ _ (unique_root_relation P hTrans hIrrefl r hR e he)
    rw [hEq,hRank];simp
  · intro v hv hP s hs
    have hmin:∀j,j≠r→v r<v j:=fun j hj=>hP _ _ (unique_root_relation P hTrans hIrrefl r hR j hj)
    have he:s=r:=by
      by_contra hne
      have h1:=hs r (Ne.symm hne)
      have h2:=hmin s hne
      omega
    subst s
    have hLen:((t.trace v).length)≤(childSet P r).card-1:=(ht v).2.2
    have hcap':2^((childSet P r).card+c r)≤2^q:=by
      unfold pot at hcap
      change (∑ x∈rootSet P,term (posetBank P c) x)≤2^q at hcap
      rw [hR,Finset.sum_singleton] at hcap
      exact hcap
    have hle:((childSet P r).card+c r)≤q:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hcap'
    have hp:0<(childSet P r).card:=Finset.card_pos.mpr hS
    omega

#print axioms minTree
#print axioms terminal_upper
end WeightedRankTwo

namespace WeightedRankTwo
open SelectionProjection

theorem pot_poset_duel {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P]
    (x y:Fin n) (c:Fin n→ℕ) (hx:pred P x=∅) (hy:pred P y=∅)
    (hne:x≠y):
    pot (posetBank (added P x y) c)=pot (duel (posetBank P c) x y):=by
  let B:=posetBank P c
  have hR:(duel B x y).roots=(posetBank (added P x y) c).roots:=(roots_duel P x y hx hy).symm
  unfold pot
  rw [←hR]
  apply Finset.sum_congr rfl
  intro r hr
  have hry:r≠y:=(Finset.mem_erase.mp hr).1
  have hC:=childSet_duel P x y r hx hy hne hry
  change 2^((childSet (added P x y) r).card+c r)=
    2^((Function.update (fun a=>(childSet P a).card) x ((childSet P x).card+1) r)+c r)
  rw [hC]
  by_cases hrx:r=x
  · subst r
    have hnot:y∉childSet P x:=by rw [child_mem,hy];simp
    simp [Finset.card_insert_of_notMem hnot]
  · simp [hrx]

theorem roots_nonempty {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P]
    (hTrans:∀a b c,P a b→P b c→P a c) (hIrrefl:∀a,¬P a a)
    (hn:0<n): (rootSet P).Nonempty:=by
  classical
  have hU:(Finset.univ:Finset (Fin n)).Nonempty:=⟨⟨0,hn⟩,Finset.mem_univ _⟩
  obtain ⟨r,_,hMin⟩:=Finset.exists_min_image Finset.univ (valuation P) hU
  refine ⟨r,(root_mem P r).mpr ?_⟩
  ext j
  simp only [pred_mem,Finset.notMem_empty,iff_false]
  intro h
  have hl:=valuation_respects P hTrans hIrrefl j r h
  have hle:=hMin j (Finset.mem_univ j)
  omega

theorem weighted_join_added {n:ℕ} (a b:Tree n) (P:Fin n→Fin n→Prop)
    (x y:Fin n) (hne:x≠y) (c:Fin n→ℕ) (d:ℕ)
    (ha:weightedUpperCorrect a (added P x y) c d)
    (hb:weightedUpperCorrect b (added P y x) c d):
    weightedUpperCorrect (.cmp x y a b) P c (d+1):=by
  have extL (v:Fin n→ℕ) (hP:∀i j,P i j→v i<v j) (h:v x<v y):
      ∀i j,added P x y i j→v i<v j:=by
    intro i j hij
    rcases hij with hij|⟨hi,hj⟩
    · exact hP _ _ hij
    · have h1:v i≤v x:=by rcases hi with rfl|hi;exact le_rfl;exact le_of_lt (hP _ _ hi)
      have h2:v y≤v j:=by rcases hj with rfl|hj;exact le_rfl;exact le_of_lt (hP _ _ hj)
      omega
  have extR (v:Fin n→ℕ) (hP:∀i j,P i j→v i<v j) (h:v y<v x):
      ∀i j,added P y x i j→v i<v j:=by
    intro i j hij
    rcases hij with hij|⟨hi,hj⟩
    · exact hP _ _ hij
    · have h1:v i≤v y:=by rcases hi with rfl|hi;exact le_rfl;exact le_of_lt (hP _ _ hi)
      have h2:v x≤v j:=by rcases hj with rfl|hj;exact le_rfl;exact le_of_lt (hP _ _ hj)
      omega
  constructor
  · intro v hv hP
    by_cases h:v x<v y
    · simpa [Tree.run,h] using ha.1 v hv (extL v hP h)
    · have hn:v x≠v y:=fun hh=>hne (hv hh)
      have h':v y<v x:=by omega
      simpa [Tree.run,h] using hb.1 v hv (extR v hP h')
  · intro v hv hP r hr
    by_cases h:v x<v y
    · have hcost:=ha.2 v hv (extL v hP h) r hr
      simp only [Tree.trace,h,if_true,List.length_cons]
      omega
    · have hn:v x≠v y:=fun hh=>hne (hv hh)
      have h':v y<v x:=by omega
      have hcost:=hb.2 v hv (extR v hP h') r hr
      simp only [Tree.trace,h,if_false,List.length_cons]
      omega

/-- Constructive upper bound matching the champion-weighted second
selection adversary. Compare the two roots with smallest exponents,
maintaining the power-of-two capacity, then find the least child of
the single remaining root. -/
theorem weighted_second_upper {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P]
    (hTrans:∀a b c,P a b→P b c→P a c) (hIrrefl:∀a,¬P a a)
    (hn:2≤n) (c:Fin n→ℕ) (q:ℕ)
    (hcap:pot (posetBank P c)≤2^q):
    ∃t:Tree n,weightedUpperCorrect t P c ((rootSet P).card+q-2):=by
  classical
  generalize hM:(rootSet P).card=m
  induction m using Nat.strong_induction_on generalizing P with
  | h m ih =>
    have hRoot:=roots_nonempty P hTrans hIrrefl (by omega)
    have hp:0<m:=by rw [←hM];exact Finset.card_pos.mpr hRoot
    by_cases hm:m=1
    · have hc:(rootSet P).card=1:=hM.trans hm
      obtain ⟨r,hr⟩:=Finset.card_eq_one.mp hc
      obtain ⟨t,ht⟩:=terminal_upper P hTrans hIrrefl hn r hr c q hcap
      refine ⟨t,?_⟩
      simpa [hm,show 1+q-2=q-1 by omega] using ht
    · have hm2:2≤m:=by omega
      let B:=posetBank P c
      obtain ⟨x,hx,hxMin⟩:=Finset.exists_min_image (rootSet P) (exponent B) hRoot
      have hR' : ((rootSet P).erase x).Nonempty:=by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem hx,hM]
        omega
      obtain ⟨y,hy,hyMin⟩:=Finset.exists_min_image ((rootSet P).erase x) (exponent B) hR'
      have hyR:y∈rootSet P:=(Finset.mem_erase.mp hy).2
      have hne:x≠y:=Ne.symm (Finset.mem_erase.mp hy).1
      have hxP:pred P x=∅:=(root_mem P x).mp hx
      have hyP:pred P y=∅:=(root_mem P y).mp hyR
      have hxy:¬P x y:=by intro h;have hz: x∈pred P y:=(pred_mem P y x).mpr h;rw [hyP] at hz;simp at hz
      have hyx:¬P y x:=by intro h;have hz: y∈pred P x:=(pred_mem P x y).mpr h;rw [hxP] at hz;simp at hz
      have hMin:∀z∈(B.roots.erase y).erase x,exponent B y≤exponent B z:=by
        intro z hz
        apply hyMin
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1,(Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2⟩
      have hc:=duel_capacity B x y q hx hyR hne (hxMin y hyR) hMin hcap
      have hcL:pot (posetBank (added P x y) c)≤2^q:=by
        rw [pot_poset_duel P x y c hxP hyP hne];exact hc.1
      have hcR:pot (posetBank (added P y x) c)≤2^q:=by
        rw [pot_poset_duel P y x c hyP hxP hne.symm];exact hc.2
      have hL:(rootSet (added P x y)).card=m-1:=by
        rw [roots_duel P x y hxP hyP,Finset.card_erase_of_mem hyR,hM]
      have hR:(rootSet (added P y x)).card=m-1:=by
        rw [roots_duel P y x hyP hxP,Finset.card_erase_of_mem hx,hM]
      have hLt:m-1<m:=by omega
      obtain ⟨a,ha⟩:=ih (m-1) hLt (added P x y) (added_trans P hTrans x y hne hyx)
        (added_irrefl P hTrans hIrrefl x y hne hyx) hcL hL
      obtain ⟨b,hb⟩:=ih (m-1) hLt (added P y x) (added_trans P hTrans y x hne.symm hxy)
        (added_irrefl P hTrans hIrrefl y x hne.symm hxy) hcR hR
      have hq:0<q:=by
        by_contra hq
        have hz:q=0:=by omega
        obtain ⟨hs,_,_⟩:=pot_split B x y hx hyR hne
        have htx:0<term B x:=Nat.pow_pos (by decide)
        have hty:0<term B y:=Nat.pow_pos (by decide)
        change pot B≤2^q at hcap
        rw [hz,pow_zero,hs] at hcap
        omega
      have hjoin:=weighted_join_added a b P x y hne c ((m-1)+q-2) ha hb
      refine ⟨.cmp x y a b,?_⟩
      rw [show (m-1+q-2)+1=m+q-2 by omega] at hjoin
      exact hjoin

#print axioms weighted_second_upper
end WeightedRankTwo

namespace WeightedRankTwo
open SelectionProjection

/-- Exact minimax weighted comparison cost for second-smallest
selection from any finite strict initial partial order. The surcharge
depends only on the true smallest key. Both necessity and sufficiency
are checked, with an arbitrary number of keys and arbitrary weights. -/
theorem weighted_second_exact {n:ℕ} (P:Fin n→Fin n→Prop) [DecidableRel P]
    (hTrans:∀a b c,P a b→P b c→P a c) (hIrrefl:∀a,¬P a a)
    (hn:2≤n) (c:Fin n→ℕ) (b:ℕ):
    (∃t:Tree n,weightedUpperCorrect t P c b) ↔
      (rootSet P).card+Nat.clog 2 (pot (posetBank P c))-2≤b:=by
  let R:=rootSet P
  let B:=posetBank P c
  let p:=pot B
  constructor
  · rintro ⟨t,ht⟩
    have hLower:=weighted_second_lower t P hTrans hIrrefl c b ht.1 ht.2
    change 2^R.card*p≤2^(b+2) at hLower
    have hR:=roots_nonempty P hTrans hIrrefl (by omega)
    have hp:1≤p:=by
      obtain ⟨r,hr⟩:=hR
      have hsingle:term B r≤∑ x∈R,term B x:=Finset.single_le_sum (f:=term B) (fun _ _=>Nat.zero_le _) hr
      have hpos:0<term B r:=Nat.pow_pos (by decide)
      change term B r≤p at hsingle
      omega
    have hpow:2^R.card≤2^(b+2):=by
      calc
        2^R.card=2^R.card*1:=by simp
        _≤2^R.card*p:=Nat.mul_le_mul_left _ hp
        _≤2^(b+2):=hLower
    have hCard:R.card≤b+2:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hpow
    let q:=b+2-R.card
    have hSum:R.card+q=b+2:=by unfold q;omega
    rw [←hSum,pow_add] at hLower
    have hcap:p≤2^q:=Nat.le_of_mul_le_mul_left hLower (Nat.pow_pos (by decide))
    have hlog:Nat.clog 2 p≤q:=(Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr hcap
    change R.card+Nat.clog 2 p-2≤b
    omega
  · intro h
    obtain ⟨t,ht⟩:=weighted_second_upper P hTrans hIrrefl hn c (Nat.clog 2 p)
      (Nat.le_pow_clog (by decide : 1<2) p)
    refine ⟨t,ht.1,?_⟩
    intro v hv hP r hr
    exact (ht.2 v hv hP r hr).trans h

#print axioms weighted_second_exact
end WeightedRankTwo
