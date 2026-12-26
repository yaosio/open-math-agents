import QuaternaryDelta

set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace QuaternaryCoreIndex
open Equiv Equiv.Perm QuaternaryRegister QuaternaryDelta
abbrev Ix (n:Nat):=Fin 4 × Fin 4 × Fin (n+1)

def rLast (n:Nat) : Fin (n+1):=Fin.last n
def r1 (n:Nat) (hn:3 ≤ n) : Fin (n+1):=⟨n-1,by omega⟩
def r2 (n:Nat) (hn:3 ≤ n) : Fin (n+1):=⟨n-2,by omega⟩

def seed (n:Nat) (g:Fin 4) : State n := fun i=>if i.val=n-1 then g else 0
def D (n:Nat) (g:Fin 4) : State n := fun i=>
  if i.val=0 then 3 else if i.val=n-1 then -g else if i.val=n then g else 0

def word {n:Nat} (x:Ix n) : State n := translateQ ((F n ^ x.2.2.val) (seed n x.1)) x.2.1

theorem delta_seed (n:Nat) (hn:3 ≤ n) (g:Fin 4) : delta (seed n g)=D n g := by
  funext i
  have hi:=i.isLt
  fin_cases g <;>
    by_cases h0:i.val=0 <;> by_cases h1:i.val=n-2 <;>
    by_cases h2:i.val=n-1 <;> by_cases h3:i.val=n
  all_goals (try omega)
  all_goals simp [delta,seed,D,h0,h1,h2,h3,show 0≠n-1 by omega] <;> (try split_ifs) <;> first | omega | decide

theorem delta_word {n:Nat} (hn:3 ≤ n) (x:Ix n) :
    delta (word x)= (R n^x.2.2.val) (D n x.1) := by
  rw [word,delta_translate,delta_rotate (by omega),delta_seed n hn]

theorem F_translate {n:Nat} (s:State n) (q:Fin 4) : F n (translateQ s q)=translateQ (F n s) q := by
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [append,translateQ,head,add_assoc,add_comm,add_left_comm]

def next {n:Nat} (x:Ix n) : Ix n :=
  if h:x.2.2.val=n then (x.1,x.2.1+1,0) else
    (x.1,x.2.1,⟨x.2.2.val+1,by have H:=x.2.2.isLt;omega⟩)

def prev {n:Nat} (x:Ix n) : Ix n :=
  if h:x.2.2.val=0 then (x.1,x.2.1-1,Fin.last n) else
    (x.1,x.2.1,⟨x.2.2.val-1,by have H:=x.2.2.isLt;omega⟩)

theorem prev_next {n:Nat} (hn:0 < n) (x:Ix n) : prev (next x)=x := by
  rcases x with ⟨g,q,r⟩
  unfold next prev
  dsimp
  split
  · rename_i h
    simp [show r=Fin.last n from Fin.ext h]
  · rename_i h
    dsimp

theorem next_prev {n:Nat} (hn:0 < n) (x:Ix n) : next (prev x)=x := by
  rcases x with ⟨g,q,r⟩
  unfold next prev
  dsimp
  split
  · rename_i h
    simp [show r=0 from Fin.ext h]
  · rename_i h
    dsimp
    have H:r.val-1≠n:=by have hh:=r.isLt;omega
    rw [dif_neg H]
    congr <;> omega

def N (n:Nat) (hn:0 < n) : Perm (Ix n):=⟨next,prev,prev_next hn,next_prev hn⟩

theorem word_next {n:Nat} (hn:0 < n) (x:Ix n) : word (next x)=F n (word x) := by
  rcases x with ⟨g,q,r⟩
  unfold word
  change translateQ ((F n ^ (next (g,q,r)).2.2.val) (seed n (next (g,q,r)).1)) (next (g,q,r)).2.1 = F n (translateQ ((F n^r.val) (seed n g)) q)
  rw [F_translate]
  unfold next
  dsimp
  split
  · rename_i h
    simp only [Fin.val_zero,pow_zero,Equiv.Perm.one_apply]
    have E : F n ((F n ^ r.val) (seed n g)) = translateQ (seed n g) 1 := by
      rw [←mul_apply,←pow_succ',h,pow_translate]
    change translateQ (seed n g) (q+1) = translateQ (F n ((F n^r.val) (seed n g))) q
    rw [E]
    funext i
    simp [translateQ,add_assoc,add_comm,add_left_comm]
  · rename_i h
    dsimp
    rw [pow_succ',mul_apply]
    rfl

def marker {n:Nat} (s:State n) (i:Fin (n+1)) : Prop := s i≠0 ∧ s (i-1)=0

def start (n:Nat) (hn:3 ≤ n) (g:Fin 4) : Fin (n+1):=
  if g=0 then 0 else r1 n hn

theorem val_prev {n:Nat} (hn:0 < n) (i:Fin (n+1)) :
    (i-1).val=if i.val=0 then n else i.val-1 := by
  have H:(1:Fin (n+1)).val=1:=by change 1%(n+1)=1;exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_sub,H]
  split
  · rename_i h
    rw [h]
    simp [Nat.mod_eq_of_lt (show n < n+1 by omega)]
  · rename_i h
    rw [show n+1-1+i.val=n+1+(i.val-1) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by have H:=i.isLt;omega)]

theorem val_next {n:Nat} (hn:0 < n) (i:Fin (n+1)) :
    (i+1).val=if i.val=n then 0 else i.val+1 := by
  have H:(1:Fin (n+1)).val=1:=by change 1%(n+1)=1;exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add,H]
  split
  · rename_i h; simp [h]
  · rename_i h
    rw [Nat.mod_eq_of_lt (by have H:=i.isLt;omega)]

theorem marker_D {n:Nat} (hn:3≤n) (g:Fin 4) (i:Fin (n+1)):
    marker (D n g) i ↔ i=start n hn g := by
  have hi:=i.isLt
  unfold marker
  have Hv:=val_prev (by omega:0<n) i
  fin_cases g <;> simp [D,start,r1,Hv] <;> (try split_ifs) <;>
     (try simp only [Fin.ext_iff,Fin.val_zero] at *) <;> (try norm_num at *) <;> (try split_ifs) <;> (try simp only [Fin.ext_iff,Fin.val_zero] at *) <;> omega

theorem D_start {n:Nat} (hn:3≤n) (g:Fin 4) :
    D n g (start n hn g)=if g=0 then 3 else -g := by
  fin_cases g <;> simp [D,start,r1,show n-1≠0 by omega]

theorem D_next_start {n:Nat} (hn:3≤n) (g:Fin 4) :
    D n g (start n hn g+1)=g := by
  fin_cases g <;> simp [D,start,r1,val_next (by omega:0<n),show 1≠n-1 by omega,show 1≠n by omega,
    show n-1≠n by omega,show n-1+1=n by omega,show n≠0 by omega,show n≠n-1 by omega]

theorem marker_signature {n:Nat} (hn:3≤n) (g h:Fin 4)
    (h1:D n g (start n hn g)=D n h (start n hn h))
    (h2:D n g (start n hn g+1)=D n h (start n hn h+1)) : g=h := by
  rwa [D_next_start hn,D_next_start hn] at h2

theorem rotated_D_index {n:Nat} (g:Fin 4) (r i:Fin (n+1)) :
    (R n^r.val) (D n g) i = D n g (i+r) := by
  rw [R_fin_index]
  congr 1
  apply Fin.ext
  simp [Fin.val_add,Nat.mod_eq_of_lt r.isLt]

theorem words_injective {n:Nat} (hn:3 ≤ n) : Function.Injective (@word n) := by
  intro x y H
  rcases x with ⟨g,q,r⟩
  rcases y with ⟨h,v,t⟩
  have HD := congrArg delta H
  rw [delta_word hn,delta_word hn] at HD
  have E : ∀ i, D n g (i+r)=D n h (i+t) := by
    intro i
    have J:=congrFun HD i
    exact (rotated_D_index g r i).symm.trans (J.trans (rotated_D_index h t i))
  let i:=start n hn g-r
  have Hi:i+r=start n hn g:=by simp [i]
  have Hm:marker (D n g) (i+r):=(marker_D hn g _).2 Hi
  have hA : D n g (i+r)=D n h (i+t):=E i
  have hB : D n g ((i+r)-1)=D n h ((i+t)-1) := by
    have J:=E (i-1)
    have Hr:(i-1)+r=(i+r)-1:=by abel
    have Ht:(i-1)+t=(i+t)-1:=by abel
    rwa [Hr,Ht] at J
  have Hm':marker (D n h) (i+t):=by
    unfold marker at *
    rw [←hA,←hB]
    exact Hm
  have Ht:i+t=start n hn h:=(marker_D hn h _).1 Hm'
  have hs1:D n g (start n hn g)=D n h (start n hn h):=by rwa [Hi,Ht] at hA
  have hs2:D n g (start n hn g+1)=D n h (start n hn h+1):=by
    have J:=E (i+1)
    have J1:(i+1)+r=(i+r)+1:=by abel
    have J2:(i+1)+t=(i+t)+1:=by abel
    rwa [J1,J2,Hi,Ht] at J
  have gh:=marker_signature hn g h hs1 hs2
  subst h
  have rt:r=t:=add_left_cancel (Hi.trans Ht.symm)
  subst t
  have J:=congrFun H 0
  change ((F n^r.val) (seed n g)) 0+q=((F n^r.val) (seed n g)) 0+v at J
  have qv:=add_left_cancel J
  subst v
  rfl

end QuaternaryCoreIndex
#print axioms QuaternaryCoreIndex.words_injective
#print axioms QuaternaryCoreIndex.marker_D
