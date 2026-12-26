import GenericCorridorPattern
import Mathlib.Tactic
namespace GenericCorridorShape
open GenericCorridorPattern
set_option maxHeartbeats 0
variable {K:Nat}

def blocks (a:Fin (K+1)) (r m i:Nat):List (L K):=
  if i=0 then [A a r]++List.replicate (m-1) (B a r)
  else if i≤m then [C a r]++List.replicate (i-1) (D a r)++List.replicate (m-i) (B a r)
  else [E a r]++List.replicate (m-1) (D a r)

theorem blocks_flat (a:Fin (K+1)) (r m i:Nat):
    (blocks a r m i).flatten=pat a r m i:=by
  by_cases H:i=0
  · simp [blocks,pat,H,rep,List.flatten_append]
  · by_cases HH:i≤m <;> simp [blocks,pat,H,HH,rep,List.flatten_append,List.append_assoc]

theorem num_blocks (a:Fin (K+1)) (r m i:Nat) (hm:0<m):
    (blocks a r m i).length=m:=by
  by_cases H:i=0
  · simp [blocks,H];omega
  · by_cases HH:i≤m <;> simp [blocks,H,HH] <;> omega

theorem block_mem (a:Fin (K+1)) (r m i:Nat) {b:L K} (hb:b∈blocks a r m i):
    b∈[A a r,B a r,C a r,D a r,E a r]:=by
  by_cases H:i=0
  · simp [blocks,H] at hb
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    tauto
  · by_cases HH:i≤m <;> simp [blocks,H,HH] at hb <;> simp only [List.mem_cons,List.not_mem_nil,or_false] <;> tauto

theorem all_block_sum (a:Fin (K+1)) (r m i:Nat) {b:L K} (hb:b∈blocks a r m i):b.sum=a:=by
  have H:=block_mem a r m i hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at H
  rcases H with rfl|rfl|rfl|rfl|rfl <;>
    simp [A,B,C,D,E,Z,List.sum_append,List.sum_replicate] <;> abel

theorem all_block_pos (a:Fin (K+1)) (r m i:Nat) {b:L K} (hb:b∈blocks a r m i):0<b.length:=by
  have H:=block_mem a r m i hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at H
  rcases H with rfl|rfl|rfl|rfl|rfl <;> simp [A,B,C,D,E,Z]

theorem flat_sum {bs:List (L K)} {a:Fin (K+1)} (h:∀ b∈bs,b.sum=a):
    bs.flatten.sum=bs.length•a:=by
  induction bs with
  | nil=>simp
  | cons b bs ih=>
    rw [List.flatten_cons,List.sum_append,h b (by simp),ih (fun b hb=>h b (by simp [hb]))]
    rw [List.length_cons,add_nsmul,one_nsmul];abel

theorem pat_sum (a:Fin (K+1)) (r m i:Nat) (hm:0<m):(pat a r m i).sum=m•a:=by
  rw [←blocks_flat,flat_sum (fun b hb=>all_block_sum a r m i hb),num_blocks _ _ _ _ hm]

theorem pat_len (a:Fin (K+1)) (r m i:Nat) (hm:0<m):
    (pat a r m i).length=m*(r+3)+2:=by
  unfold pat
  split
  · simp only [List.length_append,rep_len,A,B,Z,List.length_cons,List.length_nil,List.length_replicate]
    have H:m-1+1=m:=by omega
    calc
      _=(m-1+1)*(r+3)+2:=by ring
      _=_:=by rw [H]
  · split
    · rename_i H0 H1
      simp only [List.length_append,rep_len,C,B,D,Z,List.length_cons,List.length_nil,List.length_replicate]
      have H:i-1+(m-i)+1=m:=by omega
      calc
        _=(i-1+(m-i)+1)*(r+3)+2:=by ring
        _=_:=by rw [H]
    · simp only [List.length_append,rep_len,E,D,Z,List.length_cons,List.length_nil,List.length_replicate]
      have H:m-1+1=m:=by omega
      calc
        _=(m-1+1)*(r+3)+2:=by ring
        _=_:=by rw [H]

def nz (l:L K):Nat:=(l.filter (fun a=>a≠0)).length
theorem nz_app (l t:L K):nz (l++t)=nz l+nz t:=by simp [nz]
theorem nz_Z (r:Nat):nz (Z (K:=K) r)=0:=by simp [nz,Z]
theorem nz_rep (l:L K) (m:Nat):nz (rep l m)=m*nz l:=by
  induction m with
  | zero=>simp [rep,nz]
  | succ m ih=>rw [rep_succ,nz_app,ih,Nat.succ_mul,Nat.add_comm]

theorem pat_nz (a:Fin (K+1)) (ha:a≠0) (r m i:Nat) (hm:0<m) (hi:i≤m+1):
    nz (pat a r m i)=m+2*i:=by
  have A0:nz (A a r)=1:=by unfold A B;rw [nz_app,nz_app,nz_Z];simp [nz,ha]
  have B0:nz (B a r)=1:=by unfold B;rw [nz_app,nz_Z];simp [nz,ha]
  have C0:nz (C a r)=3:=by unfold C;rw [nz_app,B0];simp [nz,ha]
  have D0:nz (D a r)=3:=by unfold D;rw [nz_app,nz_Z];simp [nz,ha]
  have E0:nz (E a r)=5:=by unfold E;rw [nz_app,D0];simp [nz,ha]
  unfold pat
  split
  · simp_all only [nz_app,nz_rep,A0,B0,Nat.mul_one,Nat.mul_zero,Nat.add_zero]
    omega
  · split <;> simp only [nz_app,nz_rep,C0,D0,B0,E0,Nat.mul_one] <;> omega

theorem zero_prefix (a:Fin (K+1)) (r m i:Nat):
    ∃ p q:L K,pat a r m i=p++q∧0<p.length∧p.sum=0:=by
  unfold pat
  split
  · exact ⟨[0],[0]++B a r++rep (B a r) (m-1),by simp [A],by simp,by simp⟩
  · split
    · exact ⟨[0],[0]++D a r++rep (D a r) (i-1)++rep (B a r) (m-i),by simp [C_eq,List.append_assoc],by simp,by simp⟩
    · exact ⟨Z r++[a,-a],[a,-a,a]++rep (D a r) (m-1),by simp [E,D,List.append_assoc],by simp,by simp [Z,List.sum_append,List.sum_replicate]⟩
end GenericCorridorShape
#print axioms GenericCorridorShape.pat_len
#print axioms GenericCorridorShape.pat_nz
