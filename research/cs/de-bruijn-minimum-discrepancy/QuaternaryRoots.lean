import QuaternaryAllColor
namespace QuaternaryRoots
open Equiv Equiv.Perm QuaternaryRegister QuaternaryDelta QuaternarySpineEdges QuaternaryEditReach QuaternaryPatternLocal QuaternaryShort QuaternaryProfiles QuaternaryBoundaryEdges QuaternaryCodes QuaternarySevenIndex QuaternarySevenStep QuaternarySevenCore QuaternarySevenValid QuaternaryPattern QuaternarySpineSafe QuaternaryCross QuaternaryBoundarySeed QuaternaryBoundaryClass QuaternaryCoreClassify QuaternaryCoreExceptions QuaternaryColorAssign QuaternaryForced QuaternaryMarker QuaternaryGreedy QuaternaryFixed QuaternaryAllColor
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem rotD_shift {n k:Nat} (hn:8≤n) (hk:k≤4) (hpos:0<k) (s:State n) (e:Fin 4):
    (R n^k) (editAt s 0 e)=editAt ((R n^k) s) (pos n (n+1-k) (by omega)) e := by
  rw [rotate_edit_any]
  congr 1
  apply Fin.ext
  rw [Fin.val_sub]
  simp [pos,Nat.mod_eq_of_lt (show k<n+1 by omega),Nat.mod_eq_of_lt (show n+1-k<n+1 by omega)]

theorem shift1n {n:Nat} (hn:8≤n) (s:State n) : (R n^(n+2)) s=(R n^1) s:=by
  funext i
  rw [R_fin_index,R_fin_index]
  have E:(n+2)%(n+1)=1%(n+1):=by rw [show n+2=n+1+1 by omega,Nat.add_mod_left]
  have J:(⟨(n+2)%(n+1),Nat.mod_lt _ (by omega)⟩:Fin (n+1))=⟨1%(n+1),Nat.mod_lt _ (by omega)⟩:=Fin.ext E
  rw [J]

theorem rootD0 {n:Nat} (hn:8≤n):
    (R n^2) (editAt ((R n^0) (D n 0)) 0 1)=tailD n [2,1] := by
  rw [pow_zero,Equiv.Perm.one_apply,rotD_shift hn (by omega) (by omega)]
  have E:(R n^2) (D n 0)=(R n^1) (tailD n [3]):=by
    change (R n^2) (D n 0)=(R n^1) (tailD n (coreCode 0))
    rw [←core_tail hn]
    rw [←mul_apply,←pow_add]
  rw [E]
  funext i
  have hi:=i.isLt
  unfold editAt pos
  simp only [←Fin.val_inj,Fin.val_mk,val1 hn]
  simp only [rotateOne hn,tailD,List.length_cons,List.length_nil,Nat.reduceAdd,val1 hn]
  all_goals by_cases hN0:i.val=n <;> (try omega)
  all_goals by_cases hN1:i.val=n-1 <;> (try omega)
  all_goals by_cases hN2:i.val=n-2 <;> (try omega)
  all_goals by_cases hN3:i.val=n-3 <;> (try omega)
  all_goals by_cases hN4:i.val=n-4 <;> (try omega)
  all_goals by_cases hN5:i.val=n-5 <;> (try omega)
  all_goals simp [hN0,hN1,hN2,hN3,hN4,hN5]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch:=omega) only [idx,Nat.sub_sub,Nat.add_assoc,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide

theorem rootD1 {n:Nat} (hn:8≤n):
    (R n^4) (editAt ((R n^(n-2)) (D n 3)) 0 1)=tailD n [3,2,3,3] := by
  rw [rotD_shift hn (by omega) (by omega),←mul_apply,←pow_add,show 4+(n-2)=n+2 by omega,shift1n hn]
  funext i
  have hi:=i.isLt
  simp only [editAt,D,tailD,pos,R_fin_index,Fin.val_mk,List.length_cons,List.length_nil,Nat.reduceAdd,←Fin.val_inj]
  simp only [Nat.mod_eq_of_lt (show 1<n+1 by omega),show (⟨1,by omega⟩:Fin (n+1))=1 by apply Fin.ext;change 1=1%(n+1);rw [Nat.mod_eq_of_lt (by omega)],val1 hn]
  by_cases hN:i.val=n <;> by_cases h1:i.val=n-1 <;> by_cases h2:i.val=n-2 <;> by_cases h3:i.val=n-3 <;> by_cases h4:i.val=n-4 <;> (try omega)
  all_goals simp [hN,h1,h2,h3,h4]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch:=omega) only [idx,Nat.sub_sub,Nat.add_assoc,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide

theorem rootD6 {n:Nat} (hn:8≤n):
    (R n^2) (editAt ((R n^n) (D n 3)) 0 2)=tailD n [1,1,1] := by
  rw [rotD_shift hn (by omega) (by omega),←mul_apply,←pow_add,show 2+n=n+2 by omega,shift1n hn]
  funext i
  have hi:=i.isLt
  simp only [editAt,D,tailD,pos,R_fin_index,Fin.val_mk,List.length_cons,List.length_nil,Nat.reduceAdd,←Fin.val_inj]
  simp only [Nat.mod_eq_of_lt (show 1<n+1 by omega),show (⟨1,by omega⟩:Fin (n+1))=1 by apply Fin.ext;change 1=1%(n+1);rw [Nat.mod_eq_of_lt (by omega)],val1 hn]
  by_cases hN:i.val=n <;> by_cases h1:i.val=n-1 <;> by_cases h2:i.val=n-2 <;> by_cases h3:i.val=n-3 <;> (try omega)
  all_goals simp [hN,h1,h2,h3]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch:=omega) only [idx,Nat.sub_sub,Nat.add_assoc,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide

theorem rootD12 {n:Nat} (hn:8≤n):
    (R n^2) (editAt ((R n^0) (D n 5)) 0 2)=tailD n [3,1,0,1,2] := by
  rw [pow_zero,Equiv.Perm.one_apply,rotD_shift hn (by omega) (by omega)]
  have E:(R n^2) (D n 5)=(R n^1) (tailD n [3,1,0,3]):=by
    change (R n^2) (D n 5)=(R n^1) (tailD n (coreCode 5))
    rw [←core_tail hn]
    rw [←mul_apply,←pow_add]
  rw [E]
  funext i
  have hi:=i.isLt
  unfold editAt pos
  simp only [←Fin.val_inj,Fin.val_mk,val1 hn]
  simp only [rotateOne hn,tailD,List.length_cons,List.length_nil,Nat.reduceAdd,val1 hn]
  all_goals by_cases hN0:i.val=n <;> (try omega)
  all_goals by_cases hN1:i.val=n-1 <;> (try omega)
  all_goals by_cases hN2:i.val=n-2 <;> (try omega)
  all_goals by_cases hN3:i.val=n-3 <;> (try omega)
  all_goals by_cases hN4:i.val=n-4 <;> (try omega)
  all_goals by_cases hN5:i.val=n-5 <;> (try omega)
  all_goals simp [hN0,hN1,hN2,hN3,hN4,hN5]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch:=omega) only [idx,Nat.sub_sub,Nat.add_assoc,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide

theorem root_connect {n:Nat} (hn:8≤n) (b:Fin 17) (x:Ix n) (k:Nat) (e:Fin 4)
    (He:QuaternarySevenStep.depth x-(head (word x)+1)=e)
    (Hc:bColor b=head (word x)+1)
    (Hd:(R n^k) (editAt ((R n^x.2.2.val) (D n x.1)) 0 e)=tailD n (bCode b)):
    Reach (spec n (by omega)) (QuaternaryAllColor.depth n hn) (bWord n b) := by
  let d:=QuaternaryAllColor.depth n hn
  let s:=word x
  have hs:s∈core n:=word_mem x
  have Dcore:d s=QuaternarySevenStep.depth x:=by
    change color (spec n (by omega)) Extra (word x)=_
    rw [color_core _ _ _ hs]
    exact d0_word (by omega) x
  have E:partner d s=changeHead s e:=by unfold partner;rw [Dcore,He]
  have Hd':delta (bWord n b)=(R n^k) (delta (partner d s)):=by
    rw [bword_delta hn,E,delta_change (by omega),delta_word (by omega),Hd]
  have T:(F n).SameCycle (partner d s) (bWord n b):=same_of_delta (by omega) Hd'
  have hN:bWord n b∉core n:=boundary_noncore hn (bword_want hn b)
  have hP:partner d s∉core n:=fun h=>hN ((same_mem (stable (by omega)) T).1 h)
  have Hcol:d (partner d s)=bColor b:=by
    rw [same_depth_of_stable (D:=spec n (by omega)) (d:=d) (depth_stable hn) hP T]
    exact depth_bword hn b
  have Hattach:d (partner d s)=head s+1:=Hcol.trans Hc
  exact Reach.orbit (Reach.attach (Reach.core s hs) Hattach) T

theorem root0 {n:Nat} (hn:8≤n):Reach (spec n (by omega)) (QuaternaryAllColor.depth n hn) (bWord n 0):=by
  apply root_connect hn 0 (0,2,0) 2 1
  · rw [word_head];simp [QuaternarySevenStep.depth,base,seed,show 0≠n by omega,show 0≠n-1 by omega] <;> decide
  · rw [word_head];simp [seed,show 0≠n-1 by omega,bColor] <;> decide
  · exact rootD0 hn

theorem root1 {n:Nat} (hn:8≤n):Reach (spec n (by omega)) (QuaternaryAllColor.depth n hn) (bWord n 1):=by
  apply root_connect hn 1 (3,0,r2 n (by omega)) 4 1
  · rw [word_head];simp [QuaternarySevenStep.depth,base,seed,r2,show n-2≠n-1 by omega,show n-2≠n by omega] <;> decide
  · rw [word_head];simp [seed,r2,show n-2≠n-1 by omega,bColor] <;> decide
  · exact rootD1 hn

theorem root6 {n:Nat} (hn:8≤n):Reach (spec n (by omega)) (QuaternaryAllColor.depth n hn) (bWord n 6):=by
  apply root_connect hn 6 (3,3,rLast n) 2 2
  · rw [word_head];simp [QuaternarySevenStep.depth,base,seed,rLast,show n≠n-1 by omega] <;> decide
  · rw [word_head];simp [seed,rLast,show n≠n-1 by omega,bColor] <;> decide
  · exact rootD6 hn

theorem root12 {n:Nat} (hn:8≤n):Reach (spec n (by omega)) (QuaternaryAllColor.depth n hn) (bWord n 12):=by
  apply root_connect hn 12 (5,0,0) 2 2
  · rw [word_head];simp [QuaternarySevenStep.depth,base,seed,show n≠0 by omega,show 0≠n-2 by omega] <;> decide
  · rw [word_head];simp [seed,show 0≠n-2 by omega,bColor] <;> decide
  · exact rootD12 hn

end QuaternaryRoots
#print axioms QuaternaryRoots.root0
#print axioms QuaternaryRoots.root12
