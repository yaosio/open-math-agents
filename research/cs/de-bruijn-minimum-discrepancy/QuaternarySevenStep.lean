import QuaternarySevenIndex
import QuaternaryFinal
namespace QuaternarySevenStep
open Equiv Equiv.Perm QuaternaryRegister QuaternarySevenIndex
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def tri (q:Fin 4) : Perm (Fin 7) :=
 if q=0 then swap 1 3 * swap 1 2
 else if q=1 then swap 0 2 * swap 0 1
 else if q=2 then swap 0 3 * swap 0 1
 else swap 0 3 * swap 0 2

def central (n:Nat) (hn:4≤n) : Perm (Ix n) where
  toFun x:=if x.2.2=r1 n hn then (tri x.2.1 x.1,x.2) else x
  invFun x:=if x.2.2=r1 n hn then ((tri x.2.1).symm x.1,x.2) else x
  left_inv x:=by rcases x with ⟨g,q,r⟩; by_cases h:r=r1 n hn <;> simp [h]
  right_inv x:=by rcases x with ⟨g,q,r⟩; by_cases h:r=r1 n hn <;> simp [h]

-- Seed 3,16,19 have indices 4,5,6.
def EA (n:Nat):Ix n:=(0,2,rLast n)
def EB (n:Nat):Ix n:=(4,2,rLast n)
def EC (n:Nat):Ix n:=(3,2,rLast n)
def ED (n:Nat):Ix n:=(4,3,0)
def EE (n:Nat):Ix n:=(1,2,0)
def EF (n:Nat):Ix n:=(5,1,rLast n)
def EG (n:Nat) (hn:4≤n):Ix n:=(0,2,r2 n hn)
def EH (n:Nat) (hn:4≤n):Ix n:=(5,2,r2 n hn)
def EI (n:Nat):Ix n:=(1,1,0)
def EJ (n:Nat):Ix n:=(6,0,rLast n)
def EK (n:Nat) (hn:4≤n):Ix n:=(4,1,r2 n hn)
def EL (n:Nat) (hn:4≤n):Ix n:=(6,1,r2 n hn)

def bridgeMap (n:Nat) (hn:4≤n) (x:Ix n):Ix n :=
  if x=EA n then EB n else if x=EB n then EA n else
  if x=EC n then ED n else if x=ED n then EC n else
  if x=EE n then EF n else if x=EF n then EE n else
  if x=EG n hn then EH n hn else if x=EH n hn then EG n hn else
  if x=EI n then EJ n else if x=EJ n then EI n else
  if x=EK n hn then EL n hn else if x=EL n hn then EK n hn else
  x

theorem r_ne (n:Nat) (hn:4≤n) :
    (0:Fin (n+1))≠r1 n hn ∧ (0:Fin (n+1))≠r2 n hn ∧ 0≠rLast n ∧
    r1 n hn≠r2 n hn ∧ r1 n hn≠rLast n ∧ r2 n hn≠rLast n := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals intro h;have H:=congrArg Fin.val h;simp [r1,r2,rLast] at H;omega

theorem bridge_inv (n:Nat) (hn:4≤n) (x:Ix n) :
    bridgeMap n hn (bridgeMap n hn x)=x := by
  obtain ⟨h01,h02,h0L,h12,h1L,h2L⟩:=r_ne n hn
  by_cases hx0:x=EA n
  · subst x
    simp [bridgeMap,EA,EB,EC,ED,EE,EF,EG,EH,EI,EJ,EK,EL,h01,h02,h0L,h12,h1L,h2L,h01.symm,h02.symm,h0L.symm,h12.symm,h1L.symm,h2L.symm]
  by_cases hx1:x=EB n
  · subst x
    simp [bridgeMap,EA,EB,EC,ED,EE,EF,EG,EH,EI,EJ,EK,EL,h01,h02,h0L,h12,h1L,h2L,h01.symm,h02.symm,h0L.symm,h12.symm,h1L.symm,h2L.symm]
  by_cases hx2:x=EC n
  · subst x
    simp [bridgeMap,EA,EB,EC,ED,EE,EF,EG,EH,EI,EJ,EK,EL,h01,h02,h0L,h12,h1L,h2L,h01.symm,h02.symm,h0L.symm,h12.symm,h1L.symm,h2L.symm]
  by_cases hx3:x=ED n
  · subst x
    simp [bridgeMap,EA,EB,EC,ED,EE,EF,EG,EH,EI,EJ,EK,EL,h01,h02,h0L,h12,h1L,h2L,h01.symm,h02.symm,h0L.symm,h12.symm,h1L.symm,h2L.symm]
  by_cases hx4:x=EE n
  · subst x
    simp [bridgeMap,EA,EB,EC,ED,EE,EF,EG,EH,EI,EJ,EK,EL,h01,h02,h0L,h12,h1L,h2L,h01.symm,h02.symm,h0L.symm,h12.symm,h1L.symm,h2L.symm]
  by_cases hx5:x=EF n
  · subst x
    simp [bridgeMap,EA,EB,EC,ED,EE,EF,EG,EH,EI,EJ,EK,EL,h01,h02,h0L,h12,h1L,h2L,h01.symm,h02.symm,h0L.symm,h12.symm,h1L.symm,h2L.symm]
  by_cases hx6:x=EG n hn
  · subst x
    simp [bridgeMap,EA,EB,EC,ED,EE,EF,EG,EH,EI,EJ,EK,EL,h01,h02,h0L,h12,h1L,h2L,h01.symm,h02.symm,h0L.symm,h12.symm,h1L.symm,h2L.symm]
  by_cases hx7:x=EH n hn
  · subst x
    simp [bridgeMap,EA,EB,EC,ED,EE,EF,EG,EH,EI,EJ,EK,EL,h01,h02,h0L,h12,h1L,h2L,h01.symm,h02.symm,h0L.symm,h12.symm,h1L.symm,h2L.symm]
  by_cases hx8:x=EI n
  · subst x
    simp [bridgeMap,EA,EB,EC,ED,EE,EF,EG,EH,EI,EJ,EK,EL,h01,h02,h0L,h12,h1L,h2L,h01.symm,h02.symm,h0L.symm,h12.symm,h1L.symm,h2L.symm]
  by_cases hx9:x=EJ n
  · subst x
    simp [bridgeMap,EA,EB,EC,ED,EE,EF,EG,EH,EI,EJ,EK,EL,h01,h02,h0L,h12,h1L,h2L,h01.symm,h02.symm,h0L.symm,h12.symm,h1L.symm,h2L.symm]
  by_cases hx10:x=EK n hn
  · subst x
    simp [bridgeMap,EA,EB,EC,ED,EE,EF,EG,EH,EI,EJ,EK,EL,h01,h02,h0L,h12,h1L,h2L,h01.symm,h02.symm,h0L.symm,h12.symm,h1L.symm,h2L.symm]
  by_cases hx11:x=EL n hn
  · subst x
    simp [bridgeMap,EA,EB,EC,ED,EE,EF,EG,EH,EI,EJ,EK,EL,h01,h02,h0L,h12,h1L,h2L,h01.symm,h02.symm,h0L.symm,h12.symm,h1L.symm,h2L.symm]
  simp [bridgeMap,hx0,hx1,hx2,hx3,hx4,hx5,hx6,hx7,hx8,hx9,hx10,hx11]

def bridges (n:Nat) (hn:4≤n) : Perm (Ix n) :=
  ⟨bridgeMap n hn,bridgeMap n hn,bridge_inv n hn,bridge_inv n hn⟩

theorem bridge_apply (n:Nat) (hn:4≤n) (x:Ix n):bridges n hn x=bridgeMap n hn x:=rfl

def sigma (n:Nat) (hn:4≤n) : Perm (Ix n) := central n hn * bridges n hn
def G (n:Nat) (hn:4≤n) : Perm (Ix n) := N n (by omega)*sigma n hn

def base (g:Fin 7) (q:Fin 4) : Fin 4 :=
  if g=0 then (if q=0∨q=1 then 3 else if q=2 then 0 else 2)
  else if g=1 then (if q=0∨q=3 then 3 else if q=1 then 0 else 2)
  else if g=2 then (if q=0 then 0 else if q=1 then 2 else 3)
  else if g=3 then (if q=0 then 2 else if q=1∨q=2 then 3 else 0)
  else if g=6 then 2 else 3

def depth {n:Nat} (x:Ix n) : Fin 4 :=
  if x.2.2.val=n then base x.1 (x.2.1+1) else base x.1 x.2.1

theorem G_eq {n:Nat} (hn:4≤n) (x:Ix n) : G n hn x=next (sigma n hn x) := rfl

theorem sigma_r1 {n:Nat} (hn:4≤n) (g:Fin 7) (q:Fin 4):
    sigma n hn (g,q,r1 n hn)=(tri q g,q,r1 n hn) := by
  obtain ⟨h01,h02,h0L,h12,h1L,h2L⟩:=r_ne n hn
  simp [sigma,bridge_apply,mul_apply,bridgeMap,EA,EB,EC,ED,EE,EF,EG,EH,EI,EJ,EK,EL,central,h01.symm,h12,h1L]

theorem sigma_early {n:Nat} (hn:4≤n) (g:Fin 7) (q:Fin 4) (r:Fin (n+1))
    (h0:r≠0) (h1:r≠r1 n hn) (h2:r≠r2 n hn) (hL:r≠rLast n):
    sigma n hn (g,q,r)=(g,q,r) := by
  simp [sigma,bridge_apply,mul_apply,bridgeMap,EA,EB,EC,ED,EE,EF,EG,EH,EI,EJ,EK,EL,central,h0,h1,h2,hL]

def sig_zero (n:Nat) (hn:4≤n) (g:Fin 7) (q:Fin 4):Ix n :=
  if g=4∧q=3 then EC n else if g=1∧q=2 then EF n else if g=1∧q=1 then EJ n else (g,q,0)
def sig_last (n:Nat) (hn:4≤n) (g:Fin 7) (q:Fin 4):Ix n :=
  if g=0∧q=2 then EB n else if g=4∧q=2 then EA n else if g=3∧q=2 then ED n else
  if g=5∧q=1 then EE n else if g=6∧q=0 then EI n else (g,q,rLast n)
def sig_r2 (n:Nat) (hn:4≤n) (g:Fin 7) (q:Fin 4):Ix n :=
  if g=0∧q=2 then EH n hn else if g=5∧q=2 then EG n hn else if g=4∧q=1 then EL n hn
  else if g=6∧q=1 then EK n hn else (g,q,r2 n hn)

theorem sigma_zero {n:Nat} (hn:4≤n) (g:Fin 7) (q:Fin 4):
   sigma n hn (g,q,0)=sig_zero n hn g q := by
  obtain ⟨h01,h02,h0L,h12,h1L,h2L⟩:=r_ne n hn
  fin_cases g <;> fin_cases q <;>
    simp [sigma,bridge_apply,mul_apply,bridgeMap,EA,EB,EC,ED,EE,EF,EG,EH,EI,EJ,EK,EL,central,sig_zero,
    h01,h02,h0L,h12,h1L,h2L,h01.symm,h02.symm,h0L.symm,h12.symm,h1L.symm,h2L.symm]
theorem sigma_last {n:Nat} (hn:4≤n) (g:Fin 7) (q:Fin 4):
   sigma n hn (g,q,rLast n)=sig_last n hn g q := by
  obtain ⟨h01,h02,h0L,h12,h1L,h2L⟩:=r_ne n hn
  fin_cases g <;> fin_cases q <;>
    simp [sigma,bridge_apply,mul_apply,bridgeMap,EA,EB,EC,ED,EE,EF,EG,EH,EI,EJ,EK,EL,central,sig_last,
    h01,h02,h0L,h12,h1L,h2L,h01.symm,h02.symm,h0L.symm,h12.symm,h1L.symm,h2L.symm]
theorem sigma_r2 {n:Nat} (hn:4≤n) (g:Fin 7) (q:Fin 4):
   sigma n hn (g,q,r2 n hn)=sig_r2 n hn g q := by
  obtain ⟨h01,h02,h0L,h12,h1L,h2L⟩:=r_ne n hn
  fin_cases g <;> fin_cases q <;>
    simp [sigma,bridge_apply,mul_apply,bridgeMap,EA,EB,EC,ED,EE,EF,EG,EH,EI,EJ,EK,EL,central,sig_r2,
    h01,h02,h0L,h12,h1L,h2L,h01.symm,h02.symm,h0L.symm,h12.symm,h1L.symm,h2L.symm]

end QuaternarySevenStep
#print axioms QuaternarySevenStep.sigma_r2
