import IntegerLift
import Mathlib.Tactic
namespace IntegerNormalize
open IntegerRegister IntegerDelta IntegerLift BalancedChecksum
  BalancedTailSparse BalancedTailTwisted CenteredChecksum GenericFree Equiv Equiv.Perm
set_option maxHeartbeats 0

theorem sum_delta (n:Nat) (s:State n):(List.ofFn (delta s)).sum=(-1:Int):=by
  rw [delta_list]
  unfold twisted
  rw [List.sum_cons,differ_sum]
  ring

theorem weighted_phase_zero {n:Nat} (hn:0<n) (s:State n):
    ∃ r:Fin (n+1), weighted (List.ofFn (delta ((F n^r.val) s))) % (n+1:Int)=0:=by
  let d:=List.ofFn (delta s)
  have HL:d.length=n+1:=List.length_ofFn
  have Hn:0<d.length:=by omega
  obtain ⟨r,Hr,_⟩:=unique_phase d Hn (sum_delta n s)
  refine ⟨⟨r.val,by rw [←HL];exact r.isLt⟩,?_⟩
  rw [delta_rotate (n:=n) (by omega),R_pow_list]
  -- n=0 is separately trivial; this theorem is only needed n>0
  have E:(d.length:Int)=n+1:=by exact_mod_cast HL
  rw [←E]
  exact Hr

theorem phase_range {n:Nat} (s:State n) (h:∀ i,0≤s i∧s i≤2)
    (r:Fin (n+1)):∀ i,0≤(F n^r.val) s i∧(F n^r.val) s i≤3:=by
  intro i
  rw [pow_index s r.val (by omega)]
  split
  · constructor <;> have H:=h ⟨i.val+r.val,by assumption⟩ <;> omega
  · constructor <;> have H:=h ⟨i.val+r.val-(n+1),by have :=i.isLt;have :=r.isLt;omega⟩ <;> omega

theorem sum_bounds {n:Nat} (u:State n) (h:∀ i,0≤u i∧u i≤3):
    0≤∑i,u i∧ (∑i,u i)≤3*(n+1:Int):=by
  constructor
  · exact Finset.sum_nonneg (fun i _=>(h i).1)
  · calc
      ∑ i,u i ≤ ∑ i:Fin (n+1),(3:Int):=Finset.sum_le_sum (fun i _=>(h i).2)
      _=3*(n+1:Int):=by simp;ring

theorem sum_of_head_tail {n:Nat} (u:State n):
    u 0+(List.ofFn (fun i:Fin n=>u i.succ)).sum=(∑i,u i):=by
  rw [←List.sum_cons,←List.ofFn_succ,List.sum_ofFn]

/-- Integer integral-mean phase is normalized to mean one using a
common translation, retaining width at most three and keeping the
head between -1 and 3. -/
theorem mean_one {n:Nat} (u:State n) (h:∀ i,0≤u i∧u i≤3)
    (hm:(∑i,u i)%(n+1:Int)=0):
    ∃ q:Int, (∑i,(u i+q))=n+1∧
      (∀ i,-1≤u i+q∧u i+q≤3) ∧
      (∀ i j,-3≤(u i+q)-(u j+q)∧(u i+q)-(u j+q)≤3):=by
  let S:Int:=∑i,u i
  let a:Int:=S/(n+1:Int)
  have HE:=Int.emod_add_mul_ediv S (n+1:Int)
  change S%(n+1:Int)=0 at hm
  rw [hm,zero_add] at HE
  have Hs:S=(n+1:Int)*a:=HE.symm
  have HB:=sum_bounds u h
  change 0≤S∧S≤3*(n+1:Int) at HB
  have Hn:0<(n+1:Int):=by positivity
  have Ha:0≤a∧a≤3:=⟨Int.ediv_nonneg HB.1 Hn.le,Int.ediv_le_of_le_mul Hn HB.2⟩
  refine ⟨1-a,?_,?_,?_⟩
  · rw [Finset.sum_add_distrib,Finset.sum_const]
    simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change S+(n+1:Int)*(1-a)=n+1
    rw [Hs];ring
  · intro i
    by_cases H0:a=0
    · have S0:S=0:=by rw [Hs,H0,mul_zero]
      have U:u i=0:=by
        have E: u i≤S:=Finset.single_le_sum (fun j _=>(h j).1) (Finset.mem_univ i)
        have H:=h i;omega
      rw [H0,U];norm_num
    · by_cases H3:a=3
      · have E:(∑ j : Fin (n+1), (3-u j))=0:=by
          rw [Finset.sum_sub_distrib,Finset.sum_const]
          simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
          change (n+1:Int)*3-S=0
          rw [Hs,H3];ring
        have U:3-u i≤∑ j : Fin (n+1), (3-u j):=Finset.single_le_sum (f:=fun j:Fin (n+1)=>3-u j) (fun j _=>sub_nonneg.mpr (h j).2) (Finset.mem_univ i)
        have Ui:u i=3:=by have H:=h i;omega
        rw [H3,Ui];norm_num
      · have H:=h i;omega
  · intro i j
    have Hi:=h i
    have Hj:=h j
    omega

end IntegerNormalize
#print axioms IntegerNormalize.mean_one
