import QuaternarySpineEdges
namespace QuaternaryShort
open Equiv Equiv.Perm QuaternaryRegister QuaternaryDelta QuaternarySpineEdges QuaternaryPatternLocal
set_option maxHeartbeats 0

def prefixD (n:Nat) (xs:List (Fin 4)) : State n := fun i=>xs.getD i.val 0

def Short (xs:List (Fin 4)):Prop :=
  0<xs.length ∧ xs.length≤5 ∧ xs.getD 0 0≠0 ∧ xs.getD (xs.length-1) 0≠0 ∧
  ∀ j:Fin xs.length, j.val≠0→xs.getD j.val 0≠0→
    ∃ a:Fin 3, a.val+1≤j.val ∧ xs.getD (j.val-(a.val+1)) 0≠0

def amount {n:Nat} (a:Fin 3) : Fin (n+1):=⟨(a.val+1)%(n+1),Nat.mod_lt _ (by omega)⟩

def shortAnchor {n:Nat} (s:State n) (i:Fin (n+1)):Prop :=
  s i≠0 ∧ ∀ a:Fin 3, s (i-amount a)=0

theorem getD_zero (xs:List (Fin 4)) (i:Nat) (hi:xs.length ≤ i):xs.getD i 0=0:=by
  simp [List.getD,List.getElem?_eq_none hi]

theorem short_anchor_unique {n:Nat} (hn:8≤n) {xs:List (Fin 4)} (H:Short xs)
    (i:Fin (n+1)):shortAnchor (prefixD n xs) i ↔ i=0 := by
  obtain ⟨hpos,hlen,hfst,hlast,hloc⟩:=H
  constructor
  · rintro ⟨hi,prev⟩
    have hiL:i.val<xs.length:=by
      by_contra! K
      exact hi (getD_zero xs i.val K)
    by_contra H0
    have hn0:i.val≠0:=fun E=>H0 (Fin.ext E)
    obtain ⟨a,ha,Hnz⟩:=hloc ⟨i.val,hiL⟩ hn0 hi
    change a.val+1 ≤ i.val at ha
    change xs.getD (i.val-(a.val+1)) 0≠0 at Hnz
    apply Hnz
    have F:=prev a
    change xs.getD (i-amount a).val 0=0 at F
    have aL:=a.isLt
    have E:(amount (n:=n) a).val=a.val+1:=by
      unfold amount;simp [Nat.mod_eq_of_lt (show a.val+1<n+1 by omega)]
    rw [Fin.val_sub,E] at F
    rw [show n+1-(a.val+1)+i.val=(n+1)+(i.val-(a.val+1)) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)] at F
    exact F
  · intro J
    subst i
    refine ⟨hfst,?_⟩
    intro a
    change xs.getD ((0:Fin (n+1))-amount a).val 0=0
    apply getD_zero
    have aL:=a.isLt
    have E:(amount (n:=n) a).val=a.val+1:=by
      unfold amount;simp [Nat.mod_eq_of_lt (show a.val+1<n+1 by omega)]
    rw [Fin.val_sub,E,Fin.val_zero,add_zero,Nat.mod_eq_of_lt (by omega)]
    omega

theorem short_anchor_rotate {n:Nat} (s:State n) (r:Nat) (i:Fin (n+1)):
    shortAnchor ((R n^r) s) i↔shortAnchor s (i+⟨r%(n+1),Nat.mod_lt _ (by omega)⟩) := by
  let k:Fin (n+1):=⟨r%(n+1),Nat.mod_lt _ (by omega)⟩
  unfold shortAnchor
  simp only [R_fin_index]
  change (s (i+k)≠0∧∀ a:Fin 3,s (i-amount a+k)=0) ↔
    (s (i+k)≠0∧∀ a:Fin 3,s (i+k-amount a)=0)
  have E:∀ a:Fin 3,i-amount a+k=i+k-amount a:=fun a=>by abel
  simp only [E]

theorem prefixD_injective {n:Nat} (hn:8≤n) {xs ys:List (Fin 4)}
    (Hx:Short xs) (Hy:Short ys) (H:prefixD n xs=prefixD n ys):xs=ys:=by
  obtain ⟨xpos,xlen,xf,xlast,xloc⟩:=Hx
  obtain ⟨ypos,ylen,yf,ylast,yloc⟩:=Hy
  have L:xs.length=ys.length:=by
    by_contra E
    rcases lt_or_gt_of_ne E with h|h
    · let j:Fin (n+1):=⟨ys.length-1,by omega⟩
      have J:=congrFun H j
      change xs.getD (ys.length-1) 0=ys.getD (ys.length-1) 0 at J
      rw [getD_zero xs (ys.length-1) (by omega)] at J
      exact ylast J.symm
    · let j:Fin (n+1):=⟨xs.length-1,by omega⟩
      have J:=congrFun H j
      change xs.getD (xs.length-1) 0=ys.getD (xs.length-1) 0 at J
      rw [getD_zero ys (xs.length-1) (by omega)] at J
      exact xlast J
  apply List.ext_getElem L
  intro j hj hj'
  have J:=congrFun H (⟨j,by omega⟩:Fin (n+1))
  change xs.getD j 0=ys.getD j 0 at J
  simpa [List.getD,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hj'] using J

theorem prefix_rotation_injective {n r k:Nat} (hn:8≤n) {xs ys:List (Fin 4)}
    (Hx:Short xs) (Hy:Short ys) (E:(R n^r) (prefixD n xs)=(R n^k) (prefixD n ys)):xs=ys:=by
  let kr:Fin (n+1):=⟨r%(n+1),Nat.mod_lt _ (by omega)⟩
  let kk:Fin (n+1):=⟨k%(n+1),Nat.mod_lt _ (by omega)⟩
  have H0:shortAnchor ((R n^r) (prefixD n xs)) (-kr):=by
    rw [short_anchor_rotate]
    change shortAnchor (prefixD n xs) (-kr+kr)
    rw [neg_add_cancel]
    exact (short_anchor_unique hn Hx 0).2 rfl
  rw [E,short_anchor_rotate] at H0
  change shortAnchor (prefixD n ys) (-kr+kk) at H0
  have F: -kr+kk=0:=(short_anchor_unique hn Hy _).1 H0
  have G:kk=kr:=by
    calc kk=kr+(-kr+kk):=by abel
         _=kr:=by rw [F,add_zero]
  apply prefixD_injective hn Hx Hy
  funext i
  have A:=congrFun E (i-kr)
  rw [R_fin_index,R_fin_index] at A
  change prefixD n xs (i-kr+kr)=prefixD n ys (i-kr+kk) at A
  rwa [G,sub_add_cancel] at A
end QuaternaryShort
#print axioms QuaternaryShort.prefix_rotation_injective
