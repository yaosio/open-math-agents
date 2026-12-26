import IntegerNormalize
import GenericCorridorResult
import FreeHeadSmallWitness
import Mathlib.Tactic
namespace ForcedChecksumReduction
open IntegerRegister IntegerDelta IntegerLift IntegerNormalize BalancedTailSparse BalancedTailTwisted
  BalancedChecksum CenteredChecksum GenericFree Equiv Equiv.Perm
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem normalized_lift {n:Nat} (hn:0<n) (s:GenericRegister.State n 4)
    (hf:¬Free s):
    ∃ w:State n,(GenericRegister.F n 4).SameCycle s (reduce w) ∧
      (∑i,w i)=n+1 ∧ (∀ i,-1≤w i∧w i≤3)∧
      (∀ i j,-3≤w i-w j∧w i-w j≤3):=by
  obtain ⟨t,Ht,ht⟩:=GenericRegister.forced_representative (by decide:2≤4) s hf
  let v:State n:=fun i=>(t i).val
  have Hv:∀ i,0≤v i∧v i≤2:=by intro i;have H:=ht i;dsimp [v];omega
  obtain ⟨r,Hr⟩:=weighted_phase_zero hn v
  let u:State n:=(F n^r.val) v
  have Hu:∀ i,0≤u i∧u i≤3:=phase_range v Hv r
  have Hred:reduce u=(GenericRegister.F n 4^r.val) t:=by
    rw [reduce_phase,from_fin]
  have Hcy:(GenericRegister.F n 4).SameCycle s (reduce u):=by
    rw [Hred];exact Ht.trans SameCycle.rfl.pow_right
  have Hm:(∑i,u i)%(n+1:Int)=0:=by
    rw [←sum_of_head_tail]
    have HL:(List.ofFn (fun i:Fin n=>u i.succ)).length=n:=List.length_ofFn
    have Hz:weighted (twisted (u 0) (List.ofFn (fun i:Fin n=>u i.succ)))%(n+1:Int)=0:=by
      rw [←delta_list]
      exact Hr
    have E:=zero_checksum_means_integer (u 0) (List.ofFn (fun i:Fin n=>u i.succ)) (by simpa [HL] using Hz)
    simpa only [HL] using E
  obtain ⟨q,Hq,Hbounds,Hrange⟩:=mean_one u Hu Hm
  let w:State n:=fun i=>u i+q
  have E:reduce w=GenericRegister.translate (reduce u) (res q):=by
    funext i;exact res_add (u i) q
  refine ⟨w,?_,Hq,Hbounds,Hrange⟩
  rw [E];exact Hcy.trans (GenericRegister.translate_cycle _ _)

theorem res_zero:res 0=0:=by decide
theorem res_neg (x:Int):res (-x)=-res x:=by
  have E:=res_add x (-x)
  rw [add_neg_cancel,res_zero] at E
  exact eq_neg_of_add_eq_zero_right E.symm
theorem res_sub (x y:Int):res (x-y)=res x-res y:=by
  simp only [sub_eq_add_neg,res_add,res_neg]

theorem reduce_delta {n:Nat} (w:State n):
    GenericDelta.delta (reduce w)=reduce (delta w):=by
  funext i
  unfold GenericDelta.delta reduce delta
  split <;> simp [res_sub,res_one]

theorem map_nonzero_le (xs:List Int):
    GenericCorridorShape.nz (xs.map res)≤nonzero xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    by_cases hx:x=0
    · subst x
      simpa [GenericCorridorShape.nz,nonzero,res_zero] using ih
    · unfold GenericCorridorShape.nz nonzero at ih ⊢
      by_cases hr:res x=0 <;> simp [hx,hr] at ih ⊢ <;> omega

theorem delta_count_le {n:Nat} (w:State n):
    GenericCorridorShape.nz (List.ofFn (GenericDelta.delta (reduce w)))≤
      nonzero (List.ofFn (delta w)):=by
  rw [reduce_delta]
  have E:List.ofFn (reduce (delta w))=(List.ofFn (delta w)).map res:=by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn,List.getElem_map,reduce]
  rw [E]
  exact map_nonzero_le _

theorem free_head_from_tail {n:Nat} (w:State n) (b:Fin 5)
    (h:Free (Fin.cons b (tailword (List.ofFn (fun i:Fin n=>w i.succ))))):
    Free (Function.update (reduce w) 0 b):=by
  let xs:=List.ofFn (fun i:Fin n=>w i.succ)
  have H:xs.length=n:=List.length_ofFn
  let f:Fin xs.length→Fin n:=fun i=>⟨i.val,by rw [←H];exact i.isLt⟩
  have Hf:StrictMono f:=fun i j h=>h
  have HE:∀ i,tailword xs i=reduce w (f i).succ:=by
    intro i
    simp [tailword,xs,reduce,f,List.get_eq_getElem]
  have W:=FreeHeadSmallWitness.head_embed_free (s:=tailword xs) (t:=fun i:Fin n=>reduce w i.succ) f Hf HE h
  have E:Fin.cons b (fun i:Fin n=>reduce w i.succ)=Function.update (reduce w) 0 b:=by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp
    · simp [Fin.succ_ne_zero]
  rw [←E]
  exact W

/-- Every nonfree five-letter orbit with more than six nonzero
twisted differences has an explicitly normalizable phase admitting
a one-head edit into a free orbit. The exception count is polynomial
in the length (one may enumerate all ≤6-nonzero difference necklaces).
No assertion about global compatible matching or connection. -/
theorem dense_forced_has_helper {n:Nat} (hn:0<n) (s:GenericRegister.State n 4)
    (hf:¬Free s)
    (hd:6<GenericCorridorShape.nz (List.ofFn (GenericDelta.delta s))):
    ∃ t b,(GenericRegister.F n 4).SameCycle s t ∧
      Free (Function.update t 0 b):=by
  obtain ⟨w,Hcy,Hsum,Hbounds,Hrange⟩:=normalized_lift hn s hf
  refine ⟨reduce w,?_⟩
  by_contra H
  have no:∀ b:Fin 5,¬Free (Function.update (reduce w) 0 b):=by
    intro b hb
    exact H ⟨b,Hcy,hb⟩
  let xs:=List.ofFn (fun i:Fin n=>w i.succ)
  have Hlen:xs.length=n:=List.length_ofFn
  have Hmean:w 0+xs.sum=xs.length+1:=by
    rw [sum_of_head_tail,Hsum,Hlen]
  have Hrange':∀x∈xs,∀y∈xs,-3≤x-y∧x-y≤3:=by
    intro x hx y hy
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hy
    exact Hrange i.succ j.succ
  have Hno:∀b:Fin 5,¬Free (Fin.cons b (tailword xs)):=fun b h=>no b (free_head_from_tail w b h)
  have E:=sparse_twisted (Hbounds 0) Hmean Hrange' Hno
  have C0:=delta_count_le w
  rw [delta_list] at C0
  change GenericCorridorShape.nz (List.ofFn (GenericDelta.delta (reduce w)))≤nonzero (twisted (w 0) xs) at C0
  have C1:=GenericCorridorResult.nz_cycle hn Hcy
  omega

end ForcedChecksumReduction
#print axioms ForcedChecksumReduction.dense_forced_has_helper
