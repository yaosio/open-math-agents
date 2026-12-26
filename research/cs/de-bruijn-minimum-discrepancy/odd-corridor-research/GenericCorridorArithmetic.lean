import Mathlib.Tactic
namespace GenericCorridorArithmetic
variable {K:Nat}
set_option maxHeartbeats 0

theorem smul_val (j:Nat) (v:Fin (K+1)) : (j•v).val=(j*v.val)%(K+1):=by
  induction j with
  | zero=>simp
  | succ j ih=>
    rw [succ_nsmul,Fin.val_add,ih,Nat.mod_add_mod,Nat.succ_mul]
theorem one_smul_val (v:Fin (K+1)) : v.val•(1:Fin (K+1))=v:=by
  by_cases hk:K=0
  · subst K;apply Fin.ext
    have H:=v.isLt
    have H2: (v.val•(1:Fin (0+1))).val<1:=(v.val•(1:Fin (0+1))).isLt
    omega
  · apply Fin.ext
    rw [smul_val]
    change v.val*(1%(K+1))%(K+1)=v.val
    rw [Nat.mod_eq_of_lt (by omega:1<K+1),Nat.mul_one,Nat.mod_eq_of_lt v.isLt]
theorem cardinal_smul (a:Fin (K+1)):(K+1)•a=0:=by
  apply Fin.ext
  rw [smul_val,Nat.mul_mod_right];rfl

theorem last_smul (a:Fin (K+1)):K•a=-a:=by
  have H:=cardinal_smul a
  rw [add_nsmul,one_nsmul] at H
  exact eq_neg_of_add_eq_zero_left H

theorem penult_smul (hk:0<K) (a:Fin (K+1)) (ha:a+a=1):(K-1)•a=-1:=by
  have H:=cardinal_smul a
  have E: (K-1+1+1)•a=(K+1)•a:=congrArg (fun j:Nat=>j•a) (by omega)
  rw [←E] at H
  simp only [add_nsmul,one_nsmul] at H
  rw [add_assoc,ha] at H
  exact eq_neg_of_add_eq_zero_left H

theorem previous_smul (hk:1<K) (a:Fin (K+1)) (ha:a+a=1):
    -((K-2)•a)=a+1:=by
  have E:=cardinal_smul a
  have H:K+1=K-2+1+1+1:=by omega
  have H':(K+1)•a=(K-2+1+1+1)•a:=congrArg (fun j:Nat=>j•a) H
  rw [H'] at E
  simp only [add_nsmul,one_nsmul] at E
  calc
    -((K-2)•a)=a+a+a:=by
      have EE:(K-2)•a+(a+a+a)=0:=by simpa [add_assoc] using E
      exact (eq_neg_of_add_eq_zero_right EE).symm
    _=a+1:=by rw [ha];exact add_comm _ _

theorem double_inj (a:Fin (K+1)) (ha:a+a=1) {b c:Fin (K+1)} (H:b+b=c+c):b=c:=by
  calc
    b=(a+a)*b:=by rw [ha,one_mul]
    _=a*(b+b):=by rw [add_mul,mul_add]
    _=a*(c+c):=by rw [H]
    _=(a+a)*c:=by rw [add_mul,mul_add]
    _=c:=by rw [ha,one_mul]

/-- Enumerate every symbol as a negative multiple of a. -/
theorem negative_multiple (a b:Fin (K+1)) (ha:a+a=1):
    ∃ j≤K,b=-(j•a):=by
  let v:=-(b+b)
  let j:=v.val
  have hj:j≤K:=Nat.lt_succ_iff.mp v.isLt
  refine ⟨j,hj,?_⟩
  apply double_inj a ha
  calc
    b+b=-(j•(1:Fin (K+1))):=by
      have E:j•(1:Fin (K+1))=v:=one_smul_val v
      rw [E];simp [v]
    _=-(j•(a+a)):=by rw [ha]
    _=-(j•a)+ -(j•a):=by rw [nsmul_add,neg_add]

end GenericCorridorArithmetic
#print axioms GenericCorridorArithmetic.negative_multiple
