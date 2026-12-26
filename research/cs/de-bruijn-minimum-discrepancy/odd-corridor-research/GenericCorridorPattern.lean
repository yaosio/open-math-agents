import Mathlib.Tactic
namespace GenericCorridorPattern
set_option maxHeartbeats 0
variable {K:Nat}
abbrev L (K:Nat):=List (Fin (K+1))
def Z (r:Nat):L K:=List.replicate r 0
def B (a:Fin (K+1)) (r:Nat):L K:=Z r++[0,0,a]
def A (a:Fin (K+1)) (r:Nat):L K:=[0,0]++B a r
def D (a:Fin (K+1)) (r:Nat):L K:=Z r++[a,-a,a]
def C (a:Fin (K+1)) (r:Nat):L K:=B a r++[-a,a]
def E (a:Fin (K+1)) (r:Nat):L K:=D a r++[-a,a]

def rep (l:L K) (n:Nat):L K:=(List.replicate n l).flatten

def Cyclic (x y:L K):Prop:=∃ a b:L K,x=a++b∧y=b++a
def DeltaVoltage (x y:L K) (v:Fin (K+1)):Prop:=
    ∃ pre suf:L K,x=pre++[0,0]++suf∧Cyclic (pre++[-v,v]++suf) y
theorem rot_self (x:L K):Cyclic x x:=⟨[],x,by simp,by simp⟩
theorem zeros_comm (r:Nat):([0,0]:L K)++Z r=Z r++[0,0]:=by
  unfold Z
  change List.replicate 2 (0:Fin (K+1))++List.replicate r 0=List.replicate r 0++List.replicate 2 0
  rw [←List.replicate_add,←List.replicate_add]
  exact congrArg (fun x=>List.replicate x (0:Fin (K+1))) (Nat.add_comm 2 r)

theorem C_eq (a:Fin (K+1)) (r:Nat):C a r=[0,0]++D a r:=by
  unfold C B D
  rw [←List.append_assoc ([0,0]:L K) (Z r) [a,-a,a],zeros_comm]
  simp [List.append_assoc]
theorem A_split (a:Fin (K+1)) (r:Nat):A a r=(Z r++[0,0])++[0,0]++[a]:=by
  unfold A B
  rw [←List.append_assoc,zeros_comm]
  simp [List.append_assoc]
theorem C_split (a:Fin (K+1)) (r:Nat):C a r=Z r++[0,0]++[a,-a,a]:=by
  simp [C,B,List.append_assoc]

theorem rep_zero (l:L K):rep l 0=[]:=rfl
theorem rep_succ (l:L K) (n:Nat):rep l (n+1)=l++rep l n:=by simp [rep,List.replicate_succ]
theorem rep_snoc (l:L K) (n:Nat):rep l (n+1)=rep l n++l:=by
  induction n with
  | zero=>simp [rep]
  | succ n ih=>
    rw [rep_succ,ih]
    rw [←List.append_assoc,←rep_succ,ih]
theorem rep_len (l:L K) (n:Nat):(rep l n).length=n*l.length:=by
  induction n with
  | zero=>simp [rep]
  | succ n ih=>rw [rep_succ,List.length_append,ih,Nat.succ_mul,Nat.add_comm]
theorem rep_sum (l:L K) (n:Nat):(rep l n).sum=n•l.sum:=by
  induction n with
  | zero=>simp [rep]
  | succ n ih=>rw [rep_succ,List.sum_append,ih,succ_nsmul];abel

/-- A corridor beginning with one long block A and m-1 short blocks B.
There are m+1 transitions: first A→C, then B→D one by one, then C→E. -/
def pat (a:Fin (K+1)) (r m i:Nat):L K:=
  if i=0 then A a r++rep (B a r) (m-1)
  else if i≤m then C a r++rep (D a r) (i-1)++rep (B a r) (m-i)
  else E a r++rep (D a r) (m-1)

theorem edge_first (a:Fin (K+1)) (r m:Nat) (hm:0<m):
    DeltaVoltage (pat a r m 0) (pat a r m 1) (-a)∧
      DeltaVoltage (pat a r m 0) (pat a r m 1) a:=by
  have H0:pat a r m 0=A a r++rep (B a r) (m-1):=by simp [pat]
  have H1:pat a r m 1=C a r++rep (B a r) (m-1):=by simp [pat,show m≠0 by omega,rep_zero]
  rw [H0,H1]
  constructor
  · refine ⟨Z r++[0,0],[a]++rep (B a r) (m-1),?_,?_⟩
    · simp [A_split,List.append_assoc]
    · rw [neg_neg]
      convert rot_self (C a r++rep (B a r) (m-1)) using 1
      simp [C_split,List.append_assoc]
  · refine ⟨[],B a r++rep (B a r) (m-1),by simp [A,List.append_assoc],?_⟩
    refine ⟨[-a,a]++rep (B a r) (m-1),B a r,?_,?_⟩
    · -- the two copies of B commute with their repetition
      have h:B a r++rep (B a r) (m-1)=rep (B a r) (m-1)++B a r:=by rw [←rep_succ,rep_snoc]
      simpa [List.append_assoc] using congrArg (fun x=>[-a,a]++x) h
    · simp [C,List.append_assoc]

theorem middle_form (a:Fin (K+1)) (r m j:Nat) (h:j<m):
    pat a r m (j+1)=C a r++rep (D a r) j++rep (B a r) (m-j-1):=by
  simp [pat,show j+1≤m by omega,show m-(j+1)=m-j-1 by omega]

theorem edge_middle (a:Fin (K+1)) (r m j:Nat) (h:j+1<m):
    DeltaVoltage (pat a r m (j+1)) (pat a r m (j+2)) (-a)∧
      DeltaVoltage (pat a r m (j+1)) (pat a r m (j+2)) a:=by
  rw [middle_form a r m j (by omega),show j+2=j+1+1 by omega,middle_form a r m (j+1) h]
  have H:m-j-1=(m-(j+1)-1)+1:=by omega
  rw [H,rep_succ]
  constructor
  · refine ⟨C a r++rep (D a r) j++Z r,[a]++rep (B a r) (m-(j+1)-1),?_,?_⟩
    · simp [B,List.append_assoc]
    · rw [neg_neg,rep_snoc]
      convert rot_self (C a r++(rep (D a r) j++D a r)++rep (B a r) (m-(j+1)-1)) using 1
      simp [D,List.append_assoc]
  · refine ⟨[],D a r++rep (D a r) j++B a r++rep (B a r) (m-(j+1)-1),?_,?_⟩
    · simp [C_eq,List.append_assoc]
    refine ⟨[-a,a]++rep (D a r) (j+1)++rep (B a r) (m-(j+1)-1),B a r,?_,?_⟩
    · rw [rep_succ]
      have h2:B a r++rep (B a r) (m-(j+1)-1)=rep (B a r) (m-(j+1)-1)++B a r:=by rw [←rep_succ,rep_snoc]
      simpa [List.append_assoc] using congrArg (fun l=>[-a,a]++D a r++rep (D a r) j++l) h2
    · simp [C,List.append_assoc]

theorem edge_last (a:Fin (K+1)) (r m:Nat) (hm:0<m):
    DeltaVoltage (pat a r m m) (pat a r m (m+1)) (-a)∧
      DeltaVoltage (pat a r m m) (pat a r m (m+1)) a:=by
  have H0:pat a r m m=C a r++rep (D a r) (m-1):=by simp [pat,show m≠0 by omega,rep_zero]
  have H1:pat a r m (m+1)=E a r++rep (D a r) (m-1):=by simp [pat,show ¬m+1≤m by omega]
  rw [H0,H1]
  constructor
  · refine ⟨Z r,[a,-a,a]++rep (D a r) (m-1),?_,?_⟩
    · simp [C_split,List.append_assoc]
    · rw [neg_neg]
      convert rot_self (E a r++rep (D a r) (m-1)) using 1
      simp [E,D,List.append_assoc]
  · refine ⟨[],D a r++rep (D a r) (m-1),by simp [C_eq,List.append_assoc],?_⟩
    refine ⟨[-a,a]++rep (D a r) (m-1),D a r,?_,?_⟩
    · have h:D a r++rep (D a r) (m-1)=rep (D a r) (m-1)++D a r:=by rw [←rep_succ,rep_snoc]
      simpa [List.append_assoc] using congrArg (fun x=>[-a,a]++x) h
    · simp [E,List.append_assoc]

theorem all_edges (a:Fin (K+1)) (r m i:Nat) (hm:0<m) (hi:i<m+1):
    DeltaVoltage (pat a r m i) (pat a r m (i+1)) a∧
      DeltaVoltage (pat a r m i) (pat a r m (i+1)) (-a):=by
  rcases i with _|i
  · exact (edge_first a r m hm).symm
  · by_cases h:i+1=m
    · rw [h]
      exact (edge_last a r m hm).symm
    · exact (edge_middle a r m i (by omega)).symm

end GenericCorridorPattern
#print axioms GenericCorridorPattern.all_edges
