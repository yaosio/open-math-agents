import QuaternaryCoreStep
namespace QuaternaryCoreSafe
open Equiv Equiv.Perm QuaternaryRegister QuaternaryCoreIndex QuaternaryCoreStep
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem has_q {n:Nat} (hn:3≤n) (g q:Fin 4) (r:Fin (n+1)):
    word (g,q,r) ⟨n-r.val,by have hr:=r.isLt;omega⟩=q := by
  rw [word_index]
  have h:r.val≤n:=by have hr:=r.isLt;omega
  simp [seed,show n-r.val+r.val=n by omega,show n≠n-1 by omega]

theorem has_qnext {n:Nat} (hn:3≤n) (g q:Fin 4) (r:Fin (n+1)) (hr:0<r.val):
    word (g,q,r) ⟨n+1-r.val,by have h:=r.isLt;omega⟩=q+1 := by
  rw [word_index]
  have h:r.val≤n:=by have hr:=r.isLt;omega
  simp [seed,show n+1-r.val+r.val=n+1 by omega,show 0≠n-1 by omega,add_comm]

theorem has_gq {n:Nat} (hn:3≤n) (g q:Fin 4) (r:Fin (n+1)) (hr:r.val<n):
    word (g,q,r) ⟨n-1-r.val,by omega⟩=g+q := by
  rw [word_index]
  simp [seed,show n-1-r.val+r.val=n-1 by omega,show n-1<n+1 by omega]

theorem has_gq_last {n:Nat} (hn:3≤n) (g q:Fin 4):
    word (g,q,rLast n) (Fin.last n)=g+q+1 := by
  rw [word_index]
  simp [seed,rLast,show ¬n+n<n+1 by omega,show n+n-(n+1)=n-1 by omega,add_assoc,add_comm,add_left_comm]

def SafeDepth (a b g q d:Fin 4) : Prop :=
  (q=a∨q=b) → (g+q=a∨g+q=b) → ¬(d=a∨d=b)

theorem safe_base (g q:Fin 4):
    SafeDepth 0 1 g q (base g q) ∧ SafeDepth 1 2 g q (base g q) := by
  fin_cases g <;> fin_cases q <;> unfold SafeDepth <;> decide

theorem safe_pure (g q:Fin 4) (h:g+q=q) : base g q≠q := by
  have E:g=0:=by exact add_right_cancel (h.trans (zero_add q).symm)
  subst g
  fin_cases q <;> decide

theorem safe_pair {n:Nat} (hn:3≤n) (x:Ix n) :
    ((∀ i,word x i=0∨word x i=1)→¬(depth x=0∨depth x=1)) ∧
    ((∀ i,word x i=1∨word x i=2)→¬(depth x=1∨depth x=2)) := by
  rcases x with ⟨g,q,r⟩
  have hr:=r.isLt
  by_cases h:r.val=n
  · have E:r=rLast n:=Fin.ext h
    subst r
    have H:=safe_base g (q+1)
    have hq:=has_qnext hn g q (rLast n) (by change 0<n;omega)
    have hg:=has_gq_last hn g q
    have E:depth (g,q,rLast n)=base g (q+1):=by simp [depth,rLast]
    constructor <;> intro hi <;> rw [E]
    · apply H.1
      · rw [←hq]; exact hi _
      · have J:=hi (Fin.last n);rw [hg] at J;simpa [add_assoc] using J
    · apply H.2
      · rw [←hq]; exact hi _
      · have J:=hi (Fin.last n);rw [hg] at J;simpa [add_assoc] using J
  · have H:=safe_base g q
    have hq:=has_q hn g q r
    have hg:=has_gq hn g q r (by omega)
    have E:depth (g,q,r)=base g q:=by simp [depth,h]
    constructor <;> intro hi <;> rw [E]
    · apply H.1
      · rw [←hq];exact hi _
      · rw [←hg];exact hi _
    · apply H.2
      · rw [←hq];exact hi _
      · rw [←hg];exact hi _

theorem safe_word_pure {n:Nat} (hn:3≤n) (x:Ix n) (a:Fin 4) (h:word x=fun _=>a) :
    depth x≠a := by
  rcases x with ⟨g,q,r⟩
  have hq:=has_q hn g q r
  rw [h] at hq
  change a=q at hq
  subst a
  by_cases e:r.val=0
  · have E:r=0:=Fin.ext e
    subst r
    have hg:=has_gq hn g q 0 (by change 0<n;omega)
    rw [h] at hg
    have E:depth (g,q,(0:Fin (n+1)))=base g q:=by simp [depth,show 0≠n by omega]
    rw [E]
    exact safe_pure g q hg.symm
  · have J:=has_qnext hn g q r (by omega)
    rw [h] at J
    change q=q+1 at J
    exfalso
    fin_cases q <;> contradiction

end QuaternaryCoreSafe
#print axioms QuaternaryCoreSafe.safe_pair
#print axioms QuaternaryCoreSafe.safe_word_pure
