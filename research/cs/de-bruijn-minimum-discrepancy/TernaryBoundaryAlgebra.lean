import TernaryCoreIndex

namespace TernaryBoundaryAlgebra
open Equiv Equiv.Perm TernaryRegister TernaryDelta TernaryCoreIndex
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def B {n:Nat} (g:Fin 4) (r:Fin (n+1)) (e:Fin 3) : State n := editAt (D n g) r e

theorem edit_index {n:Nat} (hn:3≤n) (s:State n) (r i:Fin (n+1)) (e:Fin 3) :
  editAt s r e i = if i.val=r.val then s i-e
    else if i.val=(if r.val=n then 0 else r.val+1) then s i+e else s i := by
  unfold editAt
  simp only [Fin.ext_iff,val_next (by omega:0<n)]

theorem rot_small {n:Nat} (s:State n) (k:Nat) (hk:k≤n) (i:Fin (n+1)):
    (R n^k) s i=s ⟨if i.val+k < n+1 then i.val+k else i.val+k-(n+1),by
      have hi:=i.isLt; split <;> omega⟩ := by
  rw [R_index]
  congr 1
  apply Fin.ext
  dsimp
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rename_i h
    rw [show i.val+k=n+1+(i.val+k-(n+1)) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by have hi:=i.isLt;omega)]
    omega

theorem D2to0 {n:Nat} (hn:3≤n) : B (2:Fin 4) (r2 n hn) 1=D n 0 := by
  funext i
  simp [B,edit_index hn,D,r2,show n-2≠n by omega]
  split_ifs <;> first | omega | decide

theorem D3to0 {n:Nat} (hn:3≤n) : B (3:Fin 4) (r2 n hn) 2=D n 0 := by
  funext i
  simp [B,edit_index hn,D,r2,show n-2≠n by omega]
  split_ifs <;> first | omega | decide

theorem D2to1 {n:Nat} (hn:3≤n) : B (2:Fin 4) (r1 n hn) 1=(R n^1) (D n 1) := by
  funext i
  rw [rot_small _ _ (by omega)]
  simp [B,edit_index hn,D,r1,show n-1≠n by omega]
  split_ifs <;> first | omega | decide



def r3 (n:Nat) (hn:3≤n):Fin (n+1):=⟨n-3,by omega⟩

theorem tail_0_zero_2 {n:Nat} (hn:3≤n) : B (0:Fin 4) 0 2=(R n^(n-1)) (D n 3) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ (n-1) (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_0_r2_1 {n:Nat} (hn:3≤n) : B (0:Fin 4) (r2 n hn) 1=(R n^0) (D n 3) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 0 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_0_r2_2 {n:Nat} (hn:3≤n) : B (0:Fin 4) (r2 n hn) 2=(R n^0) (D n 2) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 0 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_0_r1_1 {n:Nat} (hn:3≤n) : B (0:Fin 4) (r1 n hn) 1=(R n^1) (D n 0) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 1 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_0_r1_2 {n:Nat} (hn:3≤n) : B (0:Fin 4) (r1 n hn) 2=(R n^0) (D n 1) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 0 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_0_last_1 {n:Nat} (hn:3≤n) : B (0:Fin 4) (rLast n) 1=(R n^n) (D n 1) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ n (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_0_last_2 {n:Nat} (hn:3≤n) : B (0:Fin 4) (rLast n) 2=(R n^n) (D n 0) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ n (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_1_r1_1 {n:Nat} (hn:3≤n) : B (1:Fin 4) (r1 n hn) 1=(R n^0) (D n 0) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 0 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_1_r1_2 {n:Nat} (hn:3≤n) : B (1:Fin 4) (r1 n hn) 2=(R n^1) (D n 0) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 1 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_1_last_2 {n:Nat} (hn:3≤n) : B (1:Fin 4) (rLast n) 2=(R n^n) (D n 2) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ n (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_2_r2_1 {n:Nat} (hn:3≤n) : B (2:Fin 4) (r2 n hn) 1=(R n^0) (D n 0) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 0 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_2_r2_2 {n:Nat} (hn:3≤n) : B (2:Fin 4) (r2 n hn) 2=(R n^0) (D n 3) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 0 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_2_r1_1 {n:Nat} (hn:3≤n) : B (2:Fin 4) (r1 n hn) 1=(R n^1) (D n 1) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 1 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_2_r1_2 {n:Nat} (hn:3≤n) : (R n^0) (B (2:Fin 4) (r1 n hn) 2)=B (1:Fin 4) (r2 n hn) 2 := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 0 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_2_last_1 {n:Nat} (hn:3≤n) : (R n^1) (B (2:Fin 4) (rLast n) 1)=B (1:Fin 4) (r3 n hn) 2 := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 1 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_2_last_2 {n:Nat} (hn:3≤n) : (R n^1) (editAt (B (2:Fin 4) (rLast n) 2) (rLast n) 2)=B (1:Fin 4) (r3 n hn) 2 := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 1 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_3_r2_1 {n:Nat} (hn:3≤n) : B (3:Fin 4) (r2 n hn) 1=(R n^0) (D n 2) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 0 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_3_r2_2 {n:Nat} (hn:3≤n) : B (3:Fin 4) (r2 n hn) 2=(R n^0) (D n 0) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 0 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_3_r1_1 {n:Nat} (hn:3≤n) : B (3:Fin 4) (r1 n hn) 1=(R n^2) (D n 0) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 2 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_3_r1_2 {n:Nat} (hn:3≤n) : (R n^(n-1)) (B (3:Fin 4) (r1 n hn) 2)=B (0:Fin 4) 0 1 := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ (n-1) (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_3_last_1 {n:Nat} (hn:3≤n) : (R n^1) (B (3:Fin 4) (rLast n) 1)=B (1:Fin 4) (r3 n hn) 1 := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 1 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

end TernaryBoundaryAlgebra
