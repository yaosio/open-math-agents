import TernaryDelta

set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace TernaryCoreIndex
open Equiv Equiv.Perm TernaryRegister TernaryDelta
abbrev Ix (n:Nat):=Fin 4 × Fin 3 × Fin (n+1)

def rLast (n:Nat) : Fin (n+1):=Fin.last n
def r1 (n:Nat) (hn:3 ≤ n) : Fin (n+1):=⟨n-1,by omega⟩
def r2 (n:Nat) (hn:3 ≤ n) : Fin (n+1):=⟨n-2,by omega⟩

def seed (n:Nat) (g:Fin 4) : State n := fun i=>
  if i.val=n then 1 else if i.val=n-1 ∧ g=1 then 2
  else if i.val=n-2 ∧ g=2 then 2 else if i.val=n-2 ∧ g=3 then 1 else 0

def D (n:Nat) (g:Fin 4) : State n := fun i=>
  if g=0 then (if i.val=n then 2 else 0)
  else if g=1 then (if i.val=n-1 ∨ i.val=n then 1 else 0)
  else if g=2 then (if i.val=n-2 then 1 else if i.val=n-1 ∨ i.val=n then 2 else 0)
  else (if i.val=n-1 then 1 else if i.val=n-2 ∨ i.val=n then 2 else 0)

def word {n:Nat} (x:Ix n) : State n := translate ((F n ^ x.2.2.val) (seed n x.1)) x.2.1

theorem delta_seed (n:Nat) (hn:3 ≤ n) (g:Fin 4) : delta (seed n g)=D n g := by
  funext i
  have hi:=i.isLt
  fin_cases g <;>
    by_cases h0:i.val=0 <;> by_cases h1:i.val=n-2 <;>
    by_cases h2:i.val=n-1 <;> by_cases h3:i.val=n
  all_goals (try omega)
  all_goals simp [delta,seed,D,h0,h1,h2,h3] <;> (try split_ifs) <;> first | omega | decide

theorem delta_word {n:Nat} (hn:3 ≤ n) (x:Ix n) :
    delta (word x)= (R n^x.2.2.val) (D n x.1) := by
  rw [word,delta_translate,delta_rotate (by omega),delta_seed n hn]

theorem F_translate {n:Nat} (s:State n) (q:Fin 3) : F n (translate s q)=translate (F n s) q := by
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [append,translate,head,add_assoc,add_comm,add_left_comm]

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
  change translate ((F n ^ (next (g,q,r)).2.2.val) (seed n (next (g,q,r)).1)) (next (g,q,r)).2.1 = F n (translate ((F n^r.val) (seed n g)) q)
  rw [F_translate]
  unfold next
  dsimp
  split
  · rename_i h
    simp only [Fin.val_zero,pow_zero,Equiv.Perm.one_apply]
    have E : F n ((F n ^ r.val) (seed n g)) = translate (seed n g) 1 := by
      rw [←mul_apply,←pow_succ',h,pow_translate]
    change translate (seed n g) (q+1) = translate (F n ((F n^r.val) (seed n g))) q
    rw [E]
    funext i
    simp [translate,add_assoc,add_comm,add_left_comm]
  · rename_i h
    dsimp
    rw [pow_succ',mul_apply]
    rfl

def marker {n:Nat} (s:State n) (i:Fin (n+1)) : Prop := s i≠0 ∧ s (i-1)=0

def start (n:Nat) (hn:3 ≤ n) (g:Fin 4) : Fin (n+1):=
  if g=0 then rLast n else if g=1 then r1 n hn else r2 n hn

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

theorem D_nonzero {n:Nat} (hn:3 ≤ n) (g:Fin 4) (i:Fin (n+1)) :
    D n g i≠0 ↔ (start n hn g).val ≤ i.val := by
  have hi:=i.isLt
  fin_cases g <;> simp [D,start,rLast,r1,r2] <;> try split_ifs <;> simp_all <;> omega
  all_goals omega

theorem start_pos {n:Nat} (hn:3 ≤ n) (g:Fin 4) : 0 < (start n hn g).val := by
  fin_cases g <;> simp [start,rLast,r1,r2] <;> omega

theorem marker_D {n:Nat} (hn:3 ≤ n) (g:Fin 4) (i:Fin (n+1)) :
    marker (D n g) i ↔ i=start n hn g := by
  unfold marker
  rw [D_nonzero hn]
  have H : D n g (i-1)=0 ↔ ¬ (start n hn g).val ≤ (i-1).val := by
    rw [←D_nonzero hn]; simp
  rw [H,val_prev (by omega)]
  have hs:=start_pos hn g
  have hi:=i.isLt
  rw [show (i=start n hn g) ↔ i.val=(start n hn g).val from Fin.ext_iff]
  split <;> omega

theorem D_start {n:Nat} (hn:3 ≤ n) (g:Fin 4) :
    D n g (start n hn g) = if g=0∨g=3 then 2 else 1 := by
  fin_cases g <;> simp [D,start,rLast,r1,r2] <;> (try split_ifs) <;> first | omega | decide

theorem D_next_start {n:Nat} (hn:3 ≤ n) (g:Fin 4) :
    D n g (start n hn g+1) = if g=0 then 0 else if g=2 then 2 else 1 := by
  fin_cases g <;> simp [D,start,rLast,r1,r2,val_next (by omega:0 < n)] <;> (try split_ifs) <;> first | omega | decide

theorem marker_signature {n:Nat} (hn:3 ≤ n) (g h:Fin 4)
    (h1:D n g (start n hn g)=D n h (start n hn h))
    (h2:D n g (start n hn g+1)=D n h (start n hn h+1)) : g=h := by
  rw [D_start hn,D_start hn] at h1
  rw [D_next_start hn,D_next_start hn] at h2
  fin_cases g <;> fin_cases h <;> simp_all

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

end TernaryCoreIndex
#print axioms TernaryCoreIndex.words_injective
#print axioms TernaryCoreIndex.marker_D
