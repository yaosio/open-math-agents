import QuaternaryProfiles
import QuaternaryBoundaryEdges
namespace QuaternaryCodes
open Equiv Equiv.Perm QuaternaryRegister QuaternaryDelta QuaternarySpineEdges QuaternaryPatternLocal QuaternaryShort QuaternaryProfiles QuaternaryBoundaryEdges QuaternarySevenIndex QuaternaryPattern
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def coreCode (g:Fin 7):List (Fin 4):=
  ![[3],[3,1,3],[2,2,3],[1,3,3],[1,2],[3,1,0,3],[3,1,1,2]] g

def bCode (g:Fin 17):List (Fin 4):=
  ![[2,1],[3,2,3,3],[2,1,2,3,3],[2,1,2,2],[2,0,3,2],[2,0,1],
    [1,1,1],[1,1,3,2],[2,3,1,3,2],[2,0,0,3,2],[2,0,0,1],[1,0,2],
    [3,1,0,1,2],[1,3,0,1,2],[3,3,2,1,2],[2,2,1,2],[1,3,1,2]] g

def bColor (g:Fin 17):Fin 4:=
  ![3,1,3,2,1,3,0,2,0,1,3,3,1,3,3,0,3] g

theorem coreCode_short (g:Fin 7):Short (coreCode g):=by fin_cases g <;> unfold Short <;> decide

theorem bCode_short (g:Fin 17):Short (bCode g):=by fin_cases g <;> unfold Short <;> decide

theorem codes_disjoint (g:Fin 7) (b:Fin 17):coreCode g≠bCode b:=by fin_cases g <;> fin_cases b <;> decide

theorem bCode_inj : Function.Injective bCode:=by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

theorem prefix_tail {n:Nat} (hn:8≤n) (xs:List (Fin 4)) (H:Short xs):
    (R n^(n+1-xs.length)) (tailD n xs)=prefixD n xs := by
  funext i
  obtain ⟨hl,hu,_,_,_⟩:=H
  have hi:=i.isLt
  rw [R_index]
  unfold tailD prefixD
  simp only [Fin.val_mk]
  by_cases J:i.val<xs.length
  · have A:i.val+(n+1-xs.length)<n+1:=by omega
    rw [Nat.mod_eq_of_lt A]
    rw [if_neg (by omega)]
    congr 1
    omega
  · have A:¬i.val+(n+1-xs.length)<n+1:=by omega
    have B:(i.val+(n+1-xs.length))%(n+1)=i.val-xs.length:=by
      rw [show i.val+(n+1-xs.length)=(n+1)+(i.val-xs.length) by omega,Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [B]
    rw [if_pos (by omega),getD_zero xs _ (by omega)]

theorem tail_short_cycle {n:Nat} (hn:8≤n) (xs:List (Fin 4)) (H:Short xs):
    (R n).SameCycle (tailD n xs) (prefixD n xs):=by
  rw [←prefix_tail hn xs H]
  exact SameCycle.rfl.pow_right

theorem core_tail {n:Nat} (hn:8≤n) (g:Fin 7):
    (R n^1) (D n g)=tailD n (coreCode g):=by
  funext i
  rw [rotateOne hn]
  have hi:=i.isLt
  fin_cases g
  all_goals simp only [D,coreCode,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one]
  all_goals unfold tailD
  all_goals (try simp only [List.length_cons,List.length_nil,Nat.reduceAdd,val1 hn])
  all_goals by_cases hN:i.val=n <;> (try omega)
  all_goals by_cases h1:i.val=n-1 <;> (try omega)
  all_goals by_cases h2:i.val=n-2 <;> (try omega)
  all_goals by_cases h3:i.val=n-3 <;> (try omega)
  all_goals by_cases hz:i.val=0 <;> (try omega)
  all_goals simp [D,coreCode,val1 hn,hN,h1,h2,h3,hz,show n≠0 by omega,show n-1≠0 by omega,show n-2≠0 by omega,show n-3≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,show n-1≠n-2 by omega]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch := omega) only [Nat.sub_sub,Nat.add_assoc,idx,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide

theorem core_short {n:Nat} (hn:8≤n) {s:State n} (hs:s∈QuaternarySevenCore.core n):
    ∃ g:Fin 7,(R n).SameCycle (delta s) (prefixD n (coreCode g)):=by
  obtain ⟨x,rfl⟩:=(QuaternarySevenCore.mem_core _).1 hs
  have A:(R n).SameCycle (D n x.1) ((R n^x.2.2.val) (D n x.1)):=SameCycle.rfl.pow_right
  have B:(R n).SameCycle (D n x.1) (tailD n (coreCode x.1)):=by
    rw [←core_tail hn]
    exact SameCycle.rfl.pow_right
  rw [delta_word (by omega)]
  exact ⟨x.1,A.symm.trans (B.trans (tail_short_cycle hn _ (coreCode_short _)))⟩

theorem short_same_eq {n:Nat} (hn:8≤n) {xs ys:List (Fin 4)} (Hx:Short xs) (Hy:Short ys)
    (E:(R n).SameCycle (prefixD n xs) (prefixD n ys)):xs=ys:=by
  obtain ⟨r,hr⟩:=E.exists_nat_pow_eq
  exact prefix_rotation_injective (r:=r) (k:=0) hn Hx Hy (by rw [pow_zero,Equiv.Perm.one_apply];exact hr)

def BoundaryWant {n:Nat} (s:State n) (c:Fin 4):Prop :=
  ∃ b:Fin 17,(R n).SameCycle (delta s) (prefixD n (bCode b)) ∧ c=bColor b

theorem boundary_want_rotate {n:Nat} (hn:0<n) {s t:State n} {c:Fin 4}
    (H:BoundaryWant s c) (E:(F n).SameCycle s t):BoundaryWant t c:=by
  obtain ⟨b,hb,hc⟩:=H
  obtain ⟨r,hr⟩:=E.exists_nat_pow_eq
  have A:(R n).SameCycle (delta s) (delta t):=by
    rw [←hr,delta_rotate hn];exact SameCycle.rfl.pow_right
  exact ⟨b,A.symm.trans hb,hc⟩

theorem boundary_unique {n:Nat} (hn:8≤n) {s t:State n} {a b:Fin 4}
    (A:BoundaryWant s a) (B:BoundaryWant t b) (E:(F n).SameCycle s t):a=b:=by
  obtain ⟨i,H,ha⟩:=boundary_want_rotate (by omega) A E
  obtain ⟨j,J,hb⟩:=B
  have F:=short_same_eq hn (bCode_short i) (bCode_short j) (H.symm.trans J)
  rw [ha,hb,bCode_inj F]

theorem boundary_noncore {n:Nat} (hn:8≤n) {s:State n} {c:Fin 4} (H:BoundaryWant s c):
    s∉QuaternarySevenCore.core n:=by
  intro hs
  obtain ⟨i,hi,hic⟩:=H
  obtain ⟨g,hg⟩:=core_short hn hs
  exact codes_disjoint g i (short_same_eq hn (coreCode_short g) (bCode_short i) (hg.symm.trans hi))

end QuaternaryCodes
#print axioms QuaternaryCodes.boundary_noncore
