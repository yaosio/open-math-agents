import GenericCorridorBridge
import GenericCorridorShape
import GenericCorridorArithmetic
import Mathlib.Tactic
namespace GenericCorridorFree
open GenericCorridorPattern GenericCorridorBridge GenericCorridorShape GenericCorridorArithmetic
  GenericRegister GenericFree
set_option maxHeartbeats 0
variable {K:Nat}

theorem prefix_value {n:Nat} {p q:L K} (h:(p++q).length=n+1) (hp:0<p.length):
    ∃ i:Fin (n+1),i.val=p.length-1∧fromList (n:=n) (p++q) i= -p.sum:=by
  have H:p.length+q.length=n+1:=by simpa using h
  refine ⟨⟨p.length-1,by omega⟩,rfl,?_⟩
  simp only [fromList,Fin.val_mk,show p.length-1+1=p.length by omega,List.take_left]

theorem flat_take_pos {bs:List (L K)} (h:∀ b∈bs,0<b.length)
    {j:Nat} (hj:0<j) (hlen:j≤bs.length):
    0<(bs.take j).flatten.length:=by
  cases bs with
  | nil=>simp at hlen;omega
  | cons b bs=>
    obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hj.ne'
    have H:=h b (by simp)
    simp [List.take_succ_cons,H]

theorem prefix_monotone {bs:List (L K)} (h:∀ b∈bs,0<b.length)
    (i j:Nat) (hij:i<j) (hj:j≤bs.length):
    (bs.take i).flatten.length<(bs.take j).flatten.length:=by
  have E:bs.take j=bs.take i++(bs.drop i).take (j-i):=by
    rw [←List.take_add,show i+(j-i)=j by omega]
  rw [E,List.flatten_append,List.length_append]
  have H:(∀ b∈bs.drop i,0<b.length):=fun b hb=>h b (List.mem_of_mem_drop hb)
  have hh: j-i≤(bs.drop i).length:=by simp;omega
  have P:=flat_take_pos H (show 0<j-i by omega) hh
  omega

theorem block_prefix {n:Nat} {bs:List (L K)} (h:bs.flatten.length=n+1)
    (hp:∀ b∈bs,0<b.length) (a:Fin (K+1)) (ha:∀ b∈bs,b.sum=a)
    (j:Nat) (hj:0<j) (hL:j≤bs.length):
    ∃ i:Fin (n+1),i.val=(bs.take j).flatten.length-1∧
      fromList (n:=n) bs.flatten i= -(j•a):=by
  have E:(bs.take j).flatten++(bs.drop j).flatten=bs.flatten:=by
    rw [←List.flatten_append,List.take_append_drop]
  have hpos:=flat_take_pos hp hj hL
  have hlen:((bs.take j).flatten++(bs.drop j).flatten).length=n+1:=by rw [E,h]
  obtain ⟨i,hi,Hi⟩:=prefix_value hlen hpos
  rw [E,flat_sum (fun b hb=>ha b (List.mem_of_mem_take hb)),List.length_take,Nat.min_eq_left hL] at Hi
  exact ⟨i,hi,Hi⟩

/-- A sequence of K-1 nonempty blocks of sum a, with 2a=1,
gives a free orbit whenever it contains a zero prefix.
The ordered block boundary symbols are  -a,-2a,...,-(K-1)a. -/
theorem free_blocks {n:Nat} (hk:4≤K) {bs:List (L K)}
    (hlen:bs.flatten.length=n+1) (hb:bs.length=K-1)
    (hp:∀ b∈bs,0<b.length)
    (a:Fin (K+1)) (ha:a+a=1) (hs:∀ b∈bs,b.sum=a)
    (zero:∃ p q:L K,bs.flatten=p++q∧0<p.length∧p.sum=0):
    Free (fromList (n:=n) bs.flatten) :=by
  obtain ⟨p,q,E,hp0,hpSum⟩:=zero
  obtain ⟨z,_,Hz⟩:=prefix_value (n:=n) (p:=p) (q:=q) (by rw [←E,hlen]) hp0
  rw [hpSum,neg_zero,←E] at Hz
  intro b hmissing
  obtain ⟨j,hj,Hj⟩:=negative_multiple a b ha
  by_cases h0:j=0
  · rw [h0,zero_nsmul,neg_zero] at Hj
    exact False.elim (hmissing z (Hz.trans Hj.symm))
  by_cases h1:j≤K-1
  · obtain ⟨i,_,Hi⟩:=block_prefix hlen hp a hs j (by omega) (by omega)
    exact False.elim (hmissing i (Hi.trans Hj.symm))
  have hK:j=K:=by omega
  rw [hK,last_smul,neg_neg] at Hj
  subst b
  obtain ⟨i,hi,Hi⟩:=block_prefix hlen hp a hs 1 (by omega) (by omega)
  obtain ⟨l,hl,Hl⟩:=block_prefix hlen hp a hs (K-2) (by omega) (by omega)
  have Hpos:=flat_take_pos hp (show 0<1 by decide) (show 1≤bs.length by omega)
  have Hmon:=prefix_monotone hp 1 (K-2) (by omega) (by omega)
  refine ⟨i,l,?_,?_,?_⟩
  · change i.val<l.val
    rw [hi,hl];omega
  · rw [Hi,one_nsmul]
    rw [←ha];abel
  · rw [Hl,previous_smul (by omega) a ha]

theorem pat_free (a:Fin (K+1)) (ha:a+a=1) (hk:4≤K) (r i:Nat):
    Free (fromList (n:=(K-1)*(r+3)+1) (pat a r (K-1) i)):=by
  rw [←blocks_flat]
  apply free_blocks hk
  · rw [blocks_flat,pat_len _ _ _ _ (by omega)]
  · exact num_blocks _ _ _ _ (by omega)
  · exact fun b hb=>all_block_pos a r (K-1) i hb
  · exact ha
  · exact fun b hb=>all_block_sum a r (K-1) i hb
  · rw [blocks_flat]
    exact zero_prefix a r (K-1) i
end GenericCorridorFree
#print axioms GenericCorridorFree.pat_free
