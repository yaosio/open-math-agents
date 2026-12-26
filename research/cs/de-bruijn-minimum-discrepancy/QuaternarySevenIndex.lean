import QuaternaryDelta

set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace QuaternarySevenIndex
open Equiv Equiv.Perm QuaternaryRegister QuaternaryDelta
abbrev Ix (n:Nat):=Fin 7 × Fin 4 × Fin (n+1)

def rLast (n:Nat) : Fin (n+1):=Fin.last n
def r1 (n:Nat) (hn:4 ≤ n) : Fin (n+1):=⟨n-1,by omega⟩
def r2 (n:Nat) (hn:4 ≤ n) : Fin (n+1):=⟨n-2,by omega⟩

def seed (n:Nat) (g:Fin 7) : State n := fun i=>
  if g.val<4 then (if i.val=n-1 then ⟨g.val%4,by omega⟩ else 0)
  else if g=4 then (if i.val=n then 3 else 0)
  else if i.val=n-2 then 1 else if i.val=n∧g=6 then 3 else 0

def D (n:Nat) (g:Fin 7) : State n := fun i=>
  if g.val<4 then
    (if i.val=0 then 3 else if i.val=n-1 then -(⟨g.val%4,by omega⟩:Fin 4) else if i.val=n then ⟨g.val%4,by omega⟩ else 0)
  else if g=4 then (if i.val=0 then 2 else if i.val=n then 1 else 0)
  else if i.val=0 then (if g=5 then 3 else 2) else if i.val=n-2 then 3 else if i.val=n-1 then 1 else if i.val=n∧g=6 then 1 else 0

def word {n:Nat} (x:Ix n) : State n := translateQ ((F n ^ x.2.2.val) (seed n x.1)) x.2.1

theorem delta_seed (n:Nat) (hn:4 ≤ n) (g:Fin 7) : delta (seed n g)=D n g := by
  funext i
  have hi:=i.isLt
  fin_cases g <;>
    by_cases h0:i.val=0 <;> by_cases h1:i.val=n-2 <;>
    by_cases h2:i.val=n-1 <;> by_cases h3:i.val=n
  all_goals (try omega)
  all_goals simp [delta,seed,D,h0,h1,h2,h3,show 0≠n-1 by omega,show 0≠n-2 by omega,show n≠n-2 by omega,show 0≠n by omega] <;> (try split_ifs) <;> first | omega | decide

theorem delta_word {n:Nat} (hn:4 ≤ n) (x:Ix n) :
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

def marker {n:Nat} (s:State n) (i:Fin (n+1)) : Prop :=
  s i≠0 ∧ s (i-1)=0

def marked {n:Nat} (s:State n) (i:Fin (n+1)) : Prop :=
  marker s i ∧ (s (i+1)≠0 ∨ ∀ j,j≠i → s j=0)

def start (n:Nat) (hn:4≤n) (g:Fin 7) : Fin (n+1) :=
  if g=0 then 0 else if g.val<4 then r1 n hn
  else if g=4 then rLast n else r2 n hn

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

theorem marker_D {n:Nat} (hn:4≤n) (g:Fin 7) (i:Fin (n+1)):
    marker (D n g) i ↔ i=start n hn g ∨ (g=5 ∧ i=0) := by
  have hi:=i.isLt
  unfold marker
  have Hv:=val_prev (by omega:0<n) i
  fin_cases g <;> simp [D,start,r1,r2,rLast,Hv] <;> (try split_ifs) <;>
     (try simp only [Fin.ext_iff,Fin.val_zero,Fin.val_last] at *) <;> (try norm_num at *) <;>
     (try split_ifs) <;> (try simp only [Fin.ext_iff,Fin.val_zero,Fin.val_last] at *) <;> omega

theorem marked_start {n:Nat} (hn:4≤n) (g:Fin 7) : marked (D n g) (start n hn g) := by
  refine ⟨(marker_D hn g _).2 (Or.inl rfl),?_⟩
  fin_cases g
  · right
    intro j hj
    simp [D,start,show j.val≠0 from fun h=>hj (Fin.ext h)]
  all_goals left; simp [D,start,r1,r2,rLast,val_next (by omega:0<n),
    show n-1≠n by omega,show n-2≠n by omega,show n-1+1=n by omega,show n-2+1=n-1 by omega,
    show n≠0 by omega,show n≠n-1 by omega,show n-1≠0 by omega,show n-1≠n-2 by omega] <;> decide

theorem marked_D {n:Nat} (hn:4≤n) (g:Fin 7) (i:Fin (n+1)):
    marked (D n g) i ↔ i=start n hn g := by
  constructor
  · intro H
    rcases (marker_D hn g i).1 H.1 with h|⟨hg,hi⟩
    · exact h
    · subst g;subst i
      rcases H.2 with h|h
      · exfalso
        apply h
        simp [D,show n≠0 by omega,show 1%(n+1)=1 by exact Nat.mod_eq_of_lt (by omega),show 1≠n-2 by omega,show 1≠n-1 by omega]
      · exfalso
        have E:=h (r2 n hn) (by intro H;have J:=congrArg Fin.val H;simp [r2] at J;omega)
        simp [D,r2,show n-2≠0 by omega] at E
  · intro h;subst i;exact marked_start hn g

theorem signature {n:Nat} (hn:4≤n) (g:Fin 7) :
    (D n g (start n hn g),D n g (start n hn g+1),D n g (start n hn g+1+1))=
      (if g=0 then (3,0,0) else if g=1 then (3,1,3) else if g=2 then (2,2,3)
       else if g=3 then (1,3,3) else if g=4 then (1,2,0) else if g=5 then (3,1,0) else (3,1,1)) := by
  have h1:(1:Fin (n+1)).val=1:=by change 1%(n+1)=1;exact Nat.mod_eq_of_lt (by omega)
  have h2:((1:Fin (n+1))+1).val=2:=by rw [val_next (by omega),h1];simp [show 1≠n by omega]
  have hL:(rLast n+1)=0:=by apply Fin.ext;rw [val_next (by omega)];simp [rLast]
  have hR1:r1 n hn+1=rLast n:=by apply Fin.ext;rw [val_next (by omega)];simp [r1,rLast,show n-1≠n by omega];omega
  have hR2:r2 n hn+1=r1 n hn:=by apply Fin.ext;rw [val_next (by omega)];simp [r1,r2,show n-2≠n by omega];omega
  fin_cases g <;> simp [start] <;> (try simp only [hR1,hR2,hL,zero_add]) <;> simp [D,h1,h2,r1,r2,rLast,
    show n-1≠0 by omega,show n-1≠n by omega,show n-2≠0 by omega,show n-2≠n-1 by omega,
    show n-2≠n by omega,show n≠0 by omega,show n≠n-1 by omega,show 1≠n-1 by omega,show 1≠n by omega,show 1%(n+1)=1 by exact Nat.mod_eq_of_lt (by omega)] <;> first | omega | decide

theorem marker_signature {n:Nat} (hn:4≤n) (g h:Fin 7)
    (h1:D n g (start n hn g)=D n h (start n hn h))
    (h2:D n g (start n hn g+1)=D n h (start n hn h+1))
    (h3:D n g (start n hn g+1+1)=D n h (start n hn h+1+1)) : g=h := by
  have E:(D n g (start n hn g),D n g (start n hn g+1),D n g (start n hn g+1+1)) =
    (D n h (start n hn h),D n h (start n hn h+1),D n h (start n hn h+1+1)):=by rw [h1,h2,h3]
  rw [signature hn,signature hn] at E
  fin_cases g <;> fin_cases h <;> simp_all

theorem rotated_D_index {n:Nat} (g:Fin 7) (r i:Fin (n+1)) :
    (R n^r.val) (D n g) i = D n g (i+r) := by
  rw [R_fin_index]
  congr 1
  apply Fin.ext
  simp [Fin.val_add,Nat.mod_eq_of_lt r.isLt]

theorem words_injective {n:Nat} (hn:4 ≤ n) : Function.Injective (@word n) := by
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
  have Hm:marked (D n g) (i+r):=(marked_D hn g _).2 Hi
  have hA : D n g (i+r)=D n h (i+t):=E i
  have hB : D n g ((i+r)-1)=D n h ((i+t)-1) := by
    have J:=E (i-1)
    have Hr:(i-1)+r=(i+r)-1:=by abel
    have Ht:(i-1)+t=(i+t)-1:=by abel
    rwa [Hr,Ht] at J
  have hC:D n g (i+r+1)=D n h (i+t+1):=by
    have J:=E (i+1)
    rwa [show i+1+r=i+r+1 by abel,show i+1+t=i+t+1 by abel] at J
  have hD:D n g (i+r+1+1)=D n h (i+t+1+1):=by
    have J:=E (i+1+1)
    rwa [show i+1+1+r=i+r+1+1 by abel,show i+1+1+t=i+t+1+1 by abel] at J
  have Hm':marked (D n h) (i+t):=by
    refine ⟨?_,?_⟩
    · unfold marker at *
      rw [←hA,←hB]
      exact Hm.1
    · rcases Hm.2 with Hnext|Hall
      · exact Or.inl (hC ▸ Hnext)
      · right
        intro j hj
        have Ej:(j-t)+t=j:=by abel
        have H:((j-t)+r)≠i+r:=by
          intro he
          have J:=add_right_cancel he
          exact hj (by rw [←Ej,J])
        have H0:=Hall ((j-t)+r) H
        have J:=E (j-t)
        rwa [H0,Ej,eq_comm] at J
  have Ht:i+t=start n hn h:=(marked_D hn h _).1 Hm'
  rw [Hi,Ht] at hA hC hD
  have gh:=marker_signature hn g h hA hC hD
  subst h
  have rt:r=t:=add_left_cancel (Hi.trans Ht.symm)
  subst t
  have J:=congrFun H 0
  change ((F n^r.val) (seed n g)) 0+q=((F n^r.val) (seed n g)) 0+v at J
  have qv:=add_left_cancel J
  subst v
  rfl

end QuaternarySevenIndex
#print axioms QuaternarySevenIndex.words_injective
#print axioms QuaternarySevenIndex.marker_D
