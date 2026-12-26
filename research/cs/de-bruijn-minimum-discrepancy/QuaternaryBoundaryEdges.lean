import QuaternarySpineEdges
namespace QuaternaryBoundaryEdges
open Equiv Equiv.Perm QuaternaryRegister QuaternaryDelta QuaternarySpineEdges QuaternaryPatternLocal
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem idx {n a b:Nat} (h:a≤n) : n-a+b-n=b-a:=by omega

def tailD (n:Nat) (xs:List (Fin 4)) : State n := fun i=>
  if i.val+xs.length<n+1 then 0 else xs.getD (i.val+xs.length-(n+1)) 0

theorem rotateOne {n:Nat} (hn:8≤n) (s:State n) (i:Fin (n+1)):
  (R n^1) s i = s (i+1) := by
  rw [R_fin_index]
  rfl

theorem rotateBack {n:Nat} (hn:8≤n) (s:State n) (i:Fin (n+1)):
  (R n^n) s i = s (i-1) := by
  rw [R_fin_index]
  have E:(⟨n%(n+1),Nat.mod_lt _ (by omega)⟩:Fin (n+1))=(-1):=by
    apply Fin.ext
    simp [Nat.mod_eq_of_lt (show n<n+1 by omega),Fin.val_neg,Fin.val_one,Nat.mod_eq_of_lt (show 1<n+1 by omega)]
  rw [E,sub_eq_add_neg]

theorem edge_1_0 {n:Nat} (hn:8≤n):
    (R n^0) (editAt (tailD n [3,2,3,3]) (pos n (n-4) (by omega)) 2) = tailD n [2,1,2,3,3] := by
  funext i
  have hi:=i.isLt

  simp only [pow_zero,Equiv.Perm.one_apply]

  unfold editAt tailD pos
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd,←Fin.val_inj,val1 hn,valm hn,Fin.val_mk]
  all_goals by_cases h0:i.val=0 <;> (try omega)
  all_goals by_cases h1:i.val=1 <;> (try omega)

  all_goals by_cases hN0:i.val=n-0 <;> (try omega)

  all_goals by_cases hN1:i.val=n-1 <;> (try omega)

  all_goals by_cases hN2:i.val=n-2 <;> (try omega)

  all_goals by_cases hN3:i.val=n-3 <;> (try omega)

  all_goals by_cases hN4:i.val=n-4 <;> (try omega)

  all_goals by_cases hN5:i.val=n-5 <;> (try omega)

  all_goals by_cases hN6:i.val=n-6 <;> (try omega)

  all_goals simp [h0,h1,hN0,hN1,hN2,hN3,hN4,hN5,hN6]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch := omega) only [Nat.sub_sub,Nat.add_assoc,idx,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide

theorem edge_1_1 {n:Nat} (hn:8≤n):
    (R n^n) (editAt (tailD n [2,1,2,3,3]) (pos n (n-1) (by omega)) 1) = tailD n [2,1,2,2] := by
  funext i
  have hi:=i.isLt

  rw [rotateBack hn]

  unfold editAt tailD pos
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd,←Fin.val_inj,val1 hn,valm hn,Fin.val_mk]
  all_goals by_cases h0:i.val=0 <;> (try omega)
  all_goals by_cases h1:i.val=1 <;> (try omega)

  all_goals by_cases hN0:i.val=n-0 <;> (try omega)

  all_goals by_cases hN1:i.val=n-1 <;> (try omega)

  all_goals by_cases hN2:i.val=n-2 <;> (try omega)

  all_goals by_cases hN3:i.val=n-3 <;> (try omega)

  all_goals by_cases hN4:i.val=n-4 <;> (try omega)

  all_goals by_cases hN5:i.val=n-5 <;> (try omega)

  all_goals by_cases hN6:i.val=n-6 <;> (try omega)

  all_goals simp [h0,h1,hN0,hN1,hN2,hN3,hN4,hN5,hN6]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch := omega) only [Nat.sub_sub,Nat.add_assoc,idx,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide

theorem edge_1_2 {n:Nat} (hn:8≤n):
    (R n^0) (editAt (tailD n [2,1,2,2]) (pos n (n-2) (by omega)) 1) = tailD n [2,0,3,2] := by
  funext i
  have hi:=i.isLt

  simp only [pow_zero,Equiv.Perm.one_apply]

  unfold editAt tailD pos
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd,←Fin.val_inj,val1 hn,valm hn,Fin.val_mk]
  all_goals by_cases h0:i.val=0 <;> (try omega)
  all_goals by_cases h1:i.val=1 <;> (try omega)

  all_goals by_cases hN0:i.val=n-0 <;> (try omega)

  all_goals by_cases hN1:i.val=n-1 <;> (try omega)

  all_goals by_cases hN2:i.val=n-2 <;> (try omega)

  all_goals by_cases hN3:i.val=n-3 <;> (try omega)

  all_goals by_cases hN4:i.val=n-4 <;> (try omega)

  all_goals by_cases hN5:i.val=n-5 <;> (try omega)

  all_goals by_cases hN6:i.val=n-6 <;> (try omega)

  all_goals simp [h0,h1,hN0,hN1,hN2,hN3,hN4,hN5,hN6]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch := omega) only [Nat.sub_sub,Nat.add_assoc,idx,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide

theorem edge_1_3 {n:Nat} (hn:8≤n):
    (R n^n) (editAt (tailD n [2,0,3,2]) (pos n (n-1) (by omega)) 2) = tailD n [2,0,1] := by
  funext i
  have hi:=i.isLt

  rw [rotateBack hn]

  unfold editAt tailD pos
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd,←Fin.val_inj,val1 hn,valm hn,Fin.val_mk]
  all_goals by_cases h0:i.val=0 <;> (try omega)
  all_goals by_cases h1:i.val=1 <;> (try omega)

  all_goals by_cases hN0:i.val=n-0 <;> (try omega)

  all_goals by_cases hN1:i.val=n-1 <;> (try omega)

  all_goals by_cases hN2:i.val=n-2 <;> (try omega)

  all_goals by_cases hN3:i.val=n-3 <;> (try omega)

  all_goals by_cases hN4:i.val=n-4 <;> (try omega)

  all_goals by_cases hN5:i.val=n-5 <;> (try omega)

  all_goals by_cases hN6:i.val=n-6 <;> (try omega)

  all_goals simp [h0,h1,hN0,hN1,hN2,hN3,hN4,hN5,hN6]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch := omega) only [Nat.sub_sub,Nat.add_assoc,idx,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide

theorem edge_2_0 {n:Nat} (hn:8≤n):
    (R n^1) (editAt (tailD n [1,1,1]) (pos n (n-0) (by omega)) 2) = tailD n [1,1,3,2] := by
  funext i
  have hi:=i.isLt

  rw [rotateOne hn]

  unfold editAt tailD pos
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd,←Fin.val_inj,val1 hn,valm hn,Fin.val_mk]
  all_goals by_cases h0:i.val=0 <;> (try omega)
  all_goals by_cases h1:i.val=1 <;> (try omega)

  all_goals by_cases hN0:i.val=n-0 <;> (try omega)

  all_goals by_cases hN1:i.val=n-1 <;> (try omega)

  all_goals by_cases hN2:i.val=n-2 <;> (try omega)

  all_goals by_cases hN3:i.val=n-3 <;> (try omega)

  all_goals by_cases hN4:i.val=n-4 <;> (try omega)

  all_goals by_cases hN5:i.val=n-5 <;> (try omega)

  all_goals by_cases hN6:i.val=n-6 <;> (try omega)

  all_goals simp [h0,h1,hN0,hN1,hN2,hN3,hN4,hN5,hN6]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch := omega) only [Nat.sub_sub,Nat.add_assoc,idx,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide

theorem edge_2_1 {n:Nat} (hn:8≤n):
    (R n^0) (editAt (tailD n [1,1,3,2]) (pos n (n-4) (by omega)) 2) = tailD n [2,3,1,3,2] := by
  funext i
  have hi:=i.isLt

  simp only [pow_zero,Equiv.Perm.one_apply]

  unfold editAt tailD pos
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd,←Fin.val_inj,val1 hn,valm hn,Fin.val_mk]
  all_goals by_cases h0:i.val=0 <;> (try omega)
  all_goals by_cases h1:i.val=1 <;> (try omega)

  all_goals by_cases hN0:i.val=n-0 <;> (try omega)

  all_goals by_cases hN1:i.val=n-1 <;> (try omega)

  all_goals by_cases hN2:i.val=n-2 <;> (try omega)

  all_goals by_cases hN3:i.val=n-3 <;> (try omega)

  all_goals by_cases hN4:i.val=n-4 <;> (try omega)

  all_goals by_cases hN5:i.val=n-5 <;> (try omega)

  all_goals by_cases hN6:i.val=n-6 <;> (try omega)

  all_goals simp [h0,h1,hN0,hN1,hN2,hN3,hN4,hN5,hN6]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch := omega) only [Nat.sub_sub,Nat.add_assoc,idx,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide

theorem edge_2_2 {n:Nat} (hn:8≤n):
    (R n^0) (editAt (tailD n [2,3,1,3,2]) (pos n (n-3) (by omega)) 3) = tailD n [2,0,0,3,2] := by
  funext i
  have hi:=i.isLt

  simp only [pow_zero,Equiv.Perm.one_apply]

  unfold editAt tailD pos
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd,←Fin.val_inj,val1 hn,valm hn,Fin.val_mk]
  all_goals by_cases h0:i.val=0 <;> (try omega)
  all_goals by_cases h1:i.val=1 <;> (try omega)

  all_goals by_cases hN0:i.val=n-0 <;> (try omega)

  all_goals by_cases hN1:i.val=n-1 <;> (try omega)

  all_goals by_cases hN2:i.val=n-2 <;> (try omega)

  all_goals by_cases hN3:i.val=n-3 <;> (try omega)

  all_goals by_cases hN4:i.val=n-4 <;> (try omega)

  all_goals by_cases hN5:i.val=n-5 <;> (try omega)

  all_goals by_cases hN6:i.val=n-6 <;> (try omega)

  all_goals simp [h0,h1,hN0,hN1,hN2,hN3,hN4,hN5,hN6]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch := omega) only [Nat.sub_sub,Nat.add_assoc,idx,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide

theorem edge_2_3 {n:Nat} (hn:8≤n):
    (R n^n) (editAt (tailD n [2,0,0,3,2]) (pos n (n-1) (by omega)) 2) = tailD n [2,0,0,1] := by
  funext i
  have hi:=i.isLt

  rw [rotateBack hn]

  unfold editAt tailD pos
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd,←Fin.val_inj,val1 hn,valm hn,Fin.val_mk]
  all_goals by_cases h0:i.val=0 <;> (try omega)
  all_goals by_cases h1:i.val=1 <;> (try omega)

  all_goals by_cases hN0:i.val=n-0 <;> (try omega)

  all_goals by_cases hN1:i.val=n-1 <;> (try omega)

  all_goals by_cases hN2:i.val=n-2 <;> (try omega)

  all_goals by_cases hN3:i.val=n-3 <;> (try omega)

  all_goals by_cases hN4:i.val=n-4 <;> (try omega)

  all_goals by_cases hN5:i.val=n-5 <;> (try omega)

  all_goals by_cases hN6:i.val=n-6 <;> (try omega)

  all_goals simp [h0,h1,hN0,hN1,hN2,hN3,hN4,hN5,hN6]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch := omega) only [Nat.sub_sub,Nat.add_assoc,idx,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide

theorem edge_3_0 {n:Nat} (hn:8≤n):
    (R n^0) (editAt (tailD n [1,1,1]) (pos n (n-1) (by omega)) 1) = tailD n [1,0,2] := by
  funext i
  have hi:=i.isLt

  simp only [pow_zero,Equiv.Perm.one_apply]

  unfold editAt tailD pos
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd,←Fin.val_inj,val1 hn,valm hn,Fin.val_mk]
  all_goals by_cases h0:i.val=0 <;> (try omega)
  all_goals by_cases h1:i.val=1 <;> (try omega)

  all_goals by_cases hN0:i.val=n-0 <;> (try omega)

  all_goals by_cases hN1:i.val=n-1 <;> (try omega)

  all_goals by_cases hN2:i.val=n-2 <;> (try omega)

  all_goals by_cases hN3:i.val=n-3 <;> (try omega)

  all_goals by_cases hN4:i.val=n-4 <;> (try omega)

  all_goals by_cases hN5:i.val=n-5 <;> (try omega)

  all_goals by_cases hN6:i.val=n-6 <;> (try omega)

  all_goals simp [h0,h1,hN0,hN1,hN2,hN3,hN4,hN5,hN6]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch := omega) only [Nat.sub_sub,Nat.add_assoc,idx,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide

theorem edge_4_0 {n:Nat} (hn:8≤n):
    (R n^0) (editAt (tailD n [3,1,0,1,2]) (pos n (n-4) (by omega)) 2) = tailD n [1,3,0,1,2] := by
  funext i
  have hi:=i.isLt

  simp only [pow_zero,Equiv.Perm.one_apply]

  unfold editAt tailD pos
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd,←Fin.val_inj,val1 hn,valm hn,Fin.val_mk]
  all_goals by_cases h0:i.val=0 <;> (try omega)
  all_goals by_cases h1:i.val=1 <;> (try omega)

  all_goals by_cases hN0:i.val=n-0 <;> (try omega)

  all_goals by_cases hN1:i.val=n-1 <;> (try omega)

  all_goals by_cases hN2:i.val=n-2 <;> (try omega)

  all_goals by_cases hN3:i.val=n-3 <;> (try omega)

  all_goals by_cases hN4:i.val=n-4 <;> (try omega)

  all_goals by_cases hN5:i.val=n-5 <;> (try omega)

  all_goals by_cases hN6:i.val=n-6 <;> (try omega)

  all_goals simp [h0,h1,hN0,hN1,hN2,hN3,hN4,hN5,hN6]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch := omega) only [Nat.sub_sub,Nat.add_assoc,idx,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide

theorem edge_5_0 {n:Nat} (hn:8≤n):
    (R n^0) (editAt (tailD n [3,1,0,1,2]) (pos n (n-3) (by omega)) 2) = tailD n [3,3,2,1,2] := by
  funext i
  have hi:=i.isLt

  simp only [pow_zero,Equiv.Perm.one_apply]

  unfold editAt tailD pos
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd,←Fin.val_inj,val1 hn,valm hn,Fin.val_mk]
  all_goals by_cases h0:i.val=0 <;> (try omega)
  all_goals by_cases h1:i.val=1 <;> (try omega)

  all_goals by_cases hN0:i.val=n-0 <;> (try omega)

  all_goals by_cases hN1:i.val=n-1 <;> (try omega)

  all_goals by_cases hN2:i.val=n-2 <;> (try omega)

  all_goals by_cases hN3:i.val=n-3 <;> (try omega)

  all_goals by_cases hN4:i.val=n-4 <;> (try omega)

  all_goals by_cases hN5:i.val=n-5 <;> (try omega)

  all_goals by_cases hN6:i.val=n-6 <;> (try omega)

  all_goals simp [h0,h1,hN0,hN1,hN2,hN3,hN4,hN5,hN6]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch := omega) only [Nat.sub_sub,Nat.add_assoc,idx,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide

theorem edge_5_1 {n:Nat} (hn:8≤n):
    (R n^0) (editAt (tailD n [3,3,2,1,2]) (pos n (n-4) (by omega)) 3) = tailD n [2,2,1,2] := by
  funext i
  have hi:=i.isLt

  simp only [pow_zero,Equiv.Perm.one_apply]

  unfold editAt tailD pos
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd,←Fin.val_inj,val1 hn,valm hn,Fin.val_mk]
  all_goals by_cases h0:i.val=0 <;> (try omega)
  all_goals by_cases h1:i.val=1 <;> (try omega)

  all_goals by_cases hN0:i.val=n-0 <;> (try omega)

  all_goals by_cases hN1:i.val=n-1 <;> (try omega)

  all_goals by_cases hN2:i.val=n-2 <;> (try omega)

  all_goals by_cases hN3:i.val=n-3 <;> (try omega)

  all_goals by_cases hN4:i.val=n-4 <;> (try omega)

  all_goals by_cases hN5:i.val=n-5 <;> (try omega)

  all_goals by_cases hN6:i.val=n-6 <;> (try omega)

  all_goals simp [h0,h1,hN0,hN1,hN2,hN3,hN4,hN5,hN6]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch := omega) only [Nat.sub_sub,Nat.add_assoc,idx,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide

theorem edge_5_2 {n:Nat} (hn:8≤n):
    (R n^0) (editAt (tailD n [2,2,1,2]) (pos n (n-3) (by omega)) 1) = tailD n [1,3,1,2] := by
  funext i
  have hi:=i.isLt

  simp only [pow_zero,Equiv.Perm.one_apply]

  unfold editAt tailD pos
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd,←Fin.val_inj,val1 hn,valm hn,Fin.val_mk]
  all_goals by_cases h0:i.val=0 <;> (try omega)
  all_goals by_cases h1:i.val=1 <;> (try omega)

  all_goals by_cases hN0:i.val=n-0 <;> (try omega)

  all_goals by_cases hN1:i.val=n-1 <;> (try omega)

  all_goals by_cases hN2:i.val=n-2 <;> (try omega)

  all_goals by_cases hN3:i.val=n-3 <;> (try omega)

  all_goals by_cases hN4:i.val=n-4 <;> (try omega)

  all_goals by_cases hN5:i.val=n-5 <;> (try omega)

  all_goals by_cases hN6:i.val=n-6 <;> (try omega)

  all_goals simp [h0,h1,hN0,hN1,hN2,hN3,hN4,hN5,hN6]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch := omega) only [Nat.sub_sub,Nat.add_assoc,idx,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide

end QuaternaryBoundaryEdges
