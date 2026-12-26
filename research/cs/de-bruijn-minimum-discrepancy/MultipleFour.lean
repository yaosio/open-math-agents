import ZigzagSystem
namespace MultipleFour
open PathDouble IsoCore LatinProlong CycleEndpoint SystemBridge

def eVal (m i:Nat):Nat := 2*(i/4)+i%2+(if 2≤i%4 then m/2 else 0)

theorem e_bound {m i:Nat} (hm:m%4=0) (hi:i<m) : eVal m i<m := by
  unfold eVal
  split <;> omega

def eFun {m:Nat} (hm:m%4=0) (i:Fin m) :Fin m := ⟨eVal m i.val,e_bound hm i.isLt⟩

theorem e_bij {m:Nat} (hm:m%4=0) : Bij (eFun hm) := by
  refine ⟨?_,?_⟩
  · intro a b h
    have H:eVal m a.val=eVal m b.val:=congrArg Fin.val h
    have ha:=a.isLt; have hb:=b.isLt
    apply Fin.ext
    unfold eVal at H
    split at H <;> split at H <;> omega
  · intro b
    have hb:=b.isLt
    by_cases h:b.val<m/2
    · let a:Fin m:=⟨4*(b.val/2)+b.val%2,by omega⟩
      refine ⟨a,Fin.ext ?_⟩
      change eVal m a.val=b.val
      unfold eVal
      have H:a.val%4<2:=by simp [a]; omega
      rw [if_neg (by omega : ¬2≤a.val%4)]
      change 2*((4*(b.val/2)+b.val%2)/4)+(4*(b.val/2)+b.val%2)%2+0=b.val
      omega
    · let a:Fin m:=⟨4*((b.val-m/2)/2)+(b.val-m/2)%2+2,by omega⟩
      refine ⟨a,Fin.ext ?_⟩
      change eVal m a.val=b.val
      unfold eVal
      have H:2≤a.val%4:=by simp [a]; omega
      rw [if_pos H]
      change 2*((4*((b.val-m/2)/2)+(b.val-m/2)%2+2)/4)+(4*((b.val-m/2)/2)+(b.val-m/2)%2+2)%2+m/2=b.val
      omega

def cVal (i:Nat):Nat := if i%4=0 then i+2 else if i%4=2 then i-2 else i

theorem c_bound {m i:Nat} (hm:m%4=0) (hi:i<m) : cVal i<m := by
  unfold cVal
  split <;> try split
  all_goals omega

def cFun {m:Nat} (hm:m%4=0) (i:Fin m) :Fin m := ⟨cVal i.val,c_bound hm i.isLt⟩

theorem c_involutive {m:Nat} (hm:m%4=0) (i:Fin m) : cFun hm (cFun hm i)=i := by
  apply Fin.ext
  change cVal (cVal i.val)=i.val
  unfold cVal
  by_cases h:i.val%4=0
  · have H:(i.val+2)%4=2:=by omega
    simp [h,H] <;> omega
  · by_cases h2:i.val%4=2
    · have H:(i.val-2)%4=0:=by omega
      simp [h,h2,H];omega
    · simp [h,h2]

def cIso {m:Nat} (hm:m%4=0) : Iso (Fin m) (Fin m) :=
  ⟨cFun hm,cFun hm,c_involutive hm,c_involutive hm⟩

theorem e_shift {m x:Nat} (hm:4≤m) (h4:m%4=0) (hx:x<m) :
    (eVal m x+m/2)%m = 2*(x/4)+x%2+(if 2≤x%4 then 0 else m/2) := by
  unfold eVal
  by_cases h:2≤x%4
  · rw [if_pos h,if_pos h]
    have E:2*(x/4)+x%2+m/2+m/2=m+(2*(x/4)+x%2):=by omega
    rw [E,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega),Nat.add_zero]
  · rw [if_neg h,if_neg h]
    rw [Nat.add_zero,Nat.mod_eq_of_lt (by omega)]

theorem block_partner {m:Nat} (hm:4≤m) (h4:m%4=0) (i:Fin m) :
    eFun h4 (CyclicOrder.next (by omega : 1<m) (cFun h4 i)) +
      ZigzagSystem.mid m (by omega) =
    eFun h4 (cFun h4 (CyclicOrder.next (by omega : 1<m) i)) := by
  apply Fin.ext
  change (eVal m ((cVal i.val+1)%m)+m/2)%m =
    eVal m (cVal ((i.val+1)%m))
  have hi:=i.isLt
  rw [e_shift hm h4 (Nat.mod_lt _ (by omega))]
  by_cases hlast:i.val+1=m
  · have H:i.val%4=3:=by omega
    have H0:i.val%4≠0:=by omega
    have H2:i.val%4≠2:=by omega
    simp only [cVal,H0,H2,if_false,hlast,Nat.mod_self]
    simp [eVal,cVal]
  · have hi1:i.val+1<m:=by omega
    rw [Nat.mod_eq_of_lt hi1]
    have hc1:cVal i.val+1<m:=by
      unfold cVal
      split <;> try split
      all_goals omega
    rw [Nat.mod_eq_of_lt hc1]
    unfold cVal
    split <;> try split <;> try split <;> try split
    all_goals unfold eVal
    all_goals try split
    all_goals try split
    all_goals omega

theorem compatible {m:Nat} (hm:4≤m) (h4:m%4=0) :
    ∃ f:Fin m→Fin m, Cyclic m (by omega) f ∧
      Cyclic m (by omega) (fun a=>f a + ZigzagSystem.mid m (by omega)) := by
  let e:=ofBij (eFun h4) (e_bij h4)
  let f:=conj e (CyclicOrder.next (by omega : 1<m))
  refine ⟨f,⟨e,?_⟩,⟨compose (cIso h4) e,?_⟩⟩
  · intro i; simp [f,conj,e.left]
  · intro i
    change f (e.to (cFun h4 i)) + ZigzagSystem.mid m (by omega) =
      e.to (cFun h4 (CyclicOrder.next (by omega : 1<m) i))
    simp only [f,conj,e.left]
    exact block_partner hm h4 i

end MultipleFour

#print axioms MultipleFour.compatible
