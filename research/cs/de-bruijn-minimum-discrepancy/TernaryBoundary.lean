import TernaryCore

namespace TernaryBoundary
open Equiv Equiv.Perm TernaryRegister TernaryDelta TernaryCoreIndex TernaryCoreStep TernaryCore TernaryGreedy BinaryGreedy

def B {n:Nat} (g:Fin 4) (r:Fin (n+1)) (e:Fin 3) : State n := editAt (D n g) r e

theorem delta_boundary {n:Nat} (hn:3≤n) (x:Ix n) (e:Fin 3) :
    delta (changeHead (word x) e)=(R n^x.2.2.val) (B x.1 x.2.2 e) := by
  rw [delta_change (by omega),delta_word hn,B,edit_rotate]

theorem same_delta_cycle {n:Nat} (hn:3≤n) {s t:State n}
    (h:(R n).SameCycle (delta s) (delta t)) : (F n).SameCycle s t := by
  obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
  exact same_of_delta (by omega) hk.symm

theorem delta_cycle_mem {n:Nat} (hn:3≤n) {S:Finset (State n)}
    (hS:∀ x,F n x∈S ↔ x∈S) {s t:State n}
    (h:(R n).SameCycle (delta s) (delta t)) : s∈S ↔ t∈S :=
  same_mem hS (same_delta_cycle hn h)

def Eligible {n:Nat} (hn:3≤n) (u:State n) : Prop :=
  ∃ (x:Ix n) (e:Fin 3), sigmaMap n hn x=x ∧
    depth x=head (changeHead (word x) e)+1 ∧
    changeHead (word x) e∉core n ∧
    (R n).SameCycle u (B x.1 x.2.2 e)

theorem eligible_mem {n:Nat} (hn:3≤n) {S:Finset (State n)}
    (hS:∀ x,F n x∈S ↔ x∈S)
    (rootClosed:∀ x∈core n,p0 n hn x=F n x → partner (d0 n hn) x∈S)
    {u:State n} (hu:Eligible hn u) :
    ∀ s,(R n).SameCycle u (delta s) → s∈S ∧ s∉core n := by
  obtain ⟨x,e,hx,hd,hout,H⟩:=hu
  let t:=changeHead (word x) e
  have hp : p0 n hn (word x)=F n (word x):=by
    rw [p0_word hn,G_eq,hx,word_next (by omega)]
  have ht:partner (d0 n hn) (word x)=t:=by
    unfold partner t
    rw [d0_word hn,hd,head_change]
    have E:head (word x)+e+1-(head (word x)+1)=e:=by abel
    rw [E]
  have hmem:t∈S:=by rw [←ht]; exact rootClosed (word x) (word_mem x) hp
  have Hd:(R n).SameCycle u (delta t) := by
    rw [delta_boundary hn]
    exact H.pow_right
  intro s hs
  exact ⟨(delta_cycle_mem hn hS (Hd.symm.trans hs)).1 hmem,
    fun h=>hout ((delta_cycle_mem hn (stable hn) (Hd.symm.trans hs)).2 h)⟩

def Certificate {n:Nat} (hn:3≤n) : Prop :=
  ∀ (g:Fin 4) (r:Fin (n+1)) (e:Fin 3), e≠0 →
    (∃ h:Fin 4,(R n).SameCycle (D n h) (B g r e)) ∨ Eligible hn (B g r e) ∨
      ∃ (t:Fin (n+1)) (b:Fin 3), Eligible hn (editAt (B g r e) t b)

theorem boundary_of_certificate {n:Nat} (hn:3≤n) (C:Certificate hn) : Boundary n hn := by
  intro S hContains hS rootClosed outsideClosed s hs e
  obtain ⟨x,rfl⟩:=(mem_core _).1 hs
  by_cases h0:e=0
  · subst e; rw [change_zero];exact hContains (word_mem _)
  let y:=changeHead (word x) e
  let b:=B x.1 x.2.2 e
  have Hy:(R n).SameCycle b (delta y) := by rw [delta_boundary hn];exact SameCycle.rfl.pow_right
  rcases C x.1 x.2.2 e h0 with H|H|H
  · obtain ⟨g,hg⟩:=H
    let z:State n:=word (g,0,0)
    have hz:delta z=D n g:=by rw [delta_word hn]; simp [z]
    have Hyz:(R n).SameCycle (delta z) (delta y):=by rw [hz];exact hg.trans Hy
    exact (delta_cycle_mem hn hS Hyz).1 (hContains (word_mem _))
  · exact (eligible_mem hn hS rootClosed H y Hy).1
  · obtain ⟨t,b',hB⟩:=H
    have Hr:(R n).SameCycle (delta y) ((R n^t.val) b) := Hy.symm.trans SameCycle.rfl.pow_right
    obtain ⟨k,hk⟩:=Hr.exists_nat_pow_eq
    let y':=(F n^k) y
    have Hdy:delta y'=(R n^t.val) b:=by unfold y';rw [delta_rotate (by omega),hk]
    let z:=changeHead y' b'
    have Hdz:delta z=(R n^t.val) (editAt b t b') := by
      unfold z
      rw [delta_change (by omega),Hdy,edit_rotate]
    have hz:(R n).SameCycle (editAt b t b') (delta z):=by rw [Hdz];exact SameCycle.rfl.pow_right
    obtain ⟨hmem,hout⟩:=eligible_mem hn hS rootClosed hB z hz
    have hBack:changeHead z (-b')=y':=by
      unfold z
      rw [change_twice,add_neg_cancel,change_zero]
    have hm:=outsideClosed z hmem hout (-b')
    rw [hBack] at hm
    exact (same_mem hS (show (F n).SameCycle y y' from SameCycle.rfl.pow_right)).2 hm

end TernaryBoundary
#print axioms TernaryBoundary.boundary_of_certificate
