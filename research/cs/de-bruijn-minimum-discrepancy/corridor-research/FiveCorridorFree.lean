import FiveCorridorFamily
import Mathlib.Tactic
namespace FiveCorridorFree
open FiveCorridorPattern FiveCorridorBridge FiveCorridorFamily FiveRegister GenericFree
set_option maxHeartbeats 0

theorem prefix_value {n:Nat} {p q:L} (h:(p++q).length=n+1) (hp:0<p.length):
    ∃ i:Fin (n+1),i.val=p.length-1∧fromList (p++q) i= -p.sum:=by
  have H:p.length+q.length=n+1:=by simpa using h
  refine ⟨⟨p.length-1,by omega⟩,rfl,?_⟩
  simp only [fromList,Fin.val_mk,show p.length-1+1=p.length by omega,List.take_left]

theorem block_free {n:Nat} (u v w:L) (h:(u++v++w).length=n+1)
    (hu:0<u.length) (hv:0<v.length) (hw:0<w.length)
    (su:u.sum=3) (sv:v.sum=3) (sw:w.sum=3)
    (zero_prefix:∃ a b:L,u=a++b∧0<a.length∧a.sum=0):
    Free (fromList (n:=n) (u++v++w)):=by
  obtain ⟨a,b,E,ha,hz⟩:=zero_prefix
  obtain ⟨i,hi,Hi⟩:=prefix_value (n:=n) (p:=u) (q:=v++w) (by simpa [List.append_assoc] using h) hu
  obtain ⟨j,hj,Hj⟩:=prefix_value (n:=n) (p:=u++v) (q:=w) h (by simp;omega)
  obtain ⟨k,hk,Hk⟩:=prefix_value (n:=n) (p:=u++v++w) (q:=[]) (by simpa using h) (by simp;omega)
  obtain ⟨z,hzi,Hz⟩:=prefix_value (n:=n) (p:=a) (q:=b++v++w) (by simpa [E,List.append_assoc] using h) ha
  have H2:fromList (n:=n) (u++v++w) i=2:=by simpa [List.append_assoc,su,show -(3:Fin 5)=2 by decide] using Hi
  have H4:fromList (n:=n) (u++v++w) j=4:=by rw [List.sum_append,su,sv] at Hj;exact Hj.trans (by decide)
  have H1:fromList (n:=n) (u++v++w) k=1:=by rw [List.sum_append,List.sum_append,su,sv,sw] at Hk;simpa using Hk.trans (by decide)
  have H0:fromList (n:=n) (u++v++w) z=0:=by simpa [E,List.append_assoc,hz] using Hz
  have IJ:i<j:=by
    change i.val<j.val
    rw [hi,hj,List.length_append];omega
  intro d hd
  fin_cases d
  · exact False.elim (hd z H0)
  · exact False.elim (hd k H1)
  · exact False.elim (hd i H2)
  · exact ⟨i,j,IJ,H2,H4⟩
  · exact False.elim (hd j H4)

theorem first_zero (r:Nat) (u:L) (h:u=A r∨u=C r∨u=E r):
    ∃ a b:L,u=a++b∧0<a.length∧a.sum=0:=by
  rcases h with rfl|rfl|rfl
  · exact ⟨[0],[0]++B r,by simp [A],by decide,by decide⟩
  · rw [C_eq]
    exact ⟨[0],[0]++D r,by simp,by decide,by decide⟩
  · refine ⟨Z r++[3,2],[3,2,3],?_,?_,?_⟩
    · simp [E,D,List.append_assoc]
    · simp
    · simp [Z,List.sum_append,List.sum_replicate]

theorem all_free (r:Nat):∀ p∈[p₀ r,p₁ r,p₂ r,p₃ r,p₄ r],Free (S r p):=by
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · apply block_free (A r) (B r) (B r) <;> try (simp [A,B,Z,List.sum_append,List.sum_replicate] <;> omega)
    exact first_zero r _ (Or.inl rfl)
  · apply block_free (C r) (B r) (B r) <;> try (simp [C,B,Z,List.sum_append,List.sum_replicate] <;> omega)
    exact first_zero r _ (Or.inr (Or.inl rfl))
  · apply block_free (C r) (D r) (B r) <;> try (simp [C,B,D,Z,List.sum_append,List.sum_replicate] <;> omega)
    exact first_zero r _ (Or.inr (Or.inl rfl))
  · apply block_free (C r) (D r) (D r) <;> try (simp [C,B,D,Z,List.sum_append,List.sum_replicate] <;> omega)
    exact first_zero r _ (Or.inr (Or.inl rfl))
  · apply block_free (E r) (D r) (D r) <;> try (simp [E,D,Z,List.sum_append,List.sum_replicate] <;> omega)
    exact first_zero r _ (Or.inr (Or.inr rfl))
end FiveCorridorFree
#print axioms FiveCorridorFree.all_free
