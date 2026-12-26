import FastWindowCheck
import Mathlib.Tactic.FinCases
namespace FastBalance
open ChunkedFinite ChunkedFast FastWindow FiniteBalance N2Block
set_option maxHeartbeats 0

structure Vec where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq

def get (v:Vec) (a:Fin 4):Int :=
  if a=0 then 0 else if a=1 then v.a else if a=2 then v.b else v.c

def step (v:Vec) (x:Nat):Vec :=
  let d:Int:=if x=0 then 1 else 0
  ⟨v.a + (if x=1 then 1 else 0)-d,
   v.b + (if x=2 then 1 else 0)-d,
   v.c + (if x=3 then 1 else 0)-d⟩

theorem step_get (v:Vec) (x:Fin 4) (a:Fin 4):
    get (step v x.val) a-get v a=(if x=a then 1 else 0)-(if x=0 then 1 else 0) := by
  fin_cases a <;> fin_cases x <;> simp [step,get]

def checkVec (v:Vec) (ld:Data) (width n:Nat):Bool :=
  let test:=fun a b z=>decide (lower ld width a b≤z ∧ z≤lower ld width a b+n)
  test 0 1 (-v.a) && test 0 2 (-v.b) && test 0 3 (-v.c) &&
  test 1 2 (v.a-v.b) && test 1 3 (v.a-v.c) && test 2 3 (v.b-v.c)

theorem checkVec_sound {v:Vec} {ld:Data} {width n:Nat}
  (h:checkVec v ld width n=true) (a b:Fin 4):
  lo ld width n a b≤get v a-get v b ∧ get v a-get v b≤lo ld width n a b+n := by
  simp only [checkVec,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h01,h02⟩,h03⟩,h12⟩,h13⟩,h23⟩
  fin_cases a <;> fin_cases b <;> simp [lo,get] at * <;> omega

def readVec (d:Data) (width b:Nat):Vec :=
  let get:=fun i=> Int.ofNat (digit d width (3*b+i))-Int.ofNat (2^(width-1))
  ⟨get 0,get 1,get 2⟩

def advance (w:Nat) (v:Vec) (i:Nat):Nat→Vec
  | 0=>v
  | t+1=>step (advance w v i t) (field w (i+t) 1)

theorem advance_shift (w:Nat) (v:Vec) (i t:Nat):
    advance w v i (t+1)=advance w (step v (field w i 1)) (i+1) t:=by
  induction t with
  | zero=>simp [advance]
  | succ t ih=>
    rw [advance,ih,advance]
    congr 2
    omega

def scan (w:Nat) (v next:Vec) (ld:Data) (width n i:Nat):Nat→Bool
  | 0=>decide (v=next)
  | t+1=>checkVec v ld width n && scan w (step v (field w i 1)) next ld width n (i+1) t

theorem scan_sound {w:Nat} {v next:Vec} {ld:Data} {width n i t:Nat}
    (h:scan w v next ld width n i t=true) :
    advance w v i t=next ∧ ∀ j<t,checkVec (advance w v i j) ld width n=true := by
  induction t generalizing v i with
  | zero=>simpa [scan,advance] using h
  | succ t ih=>
    simp only [scan,Bool.and_eq_true] at h
    have J:=ih h.2
    refine ⟨by rw [advance_shift,J.1],?_⟩
    intro j hj
    by_cases H:j=0
    · subst j
      exact h.1
    · have E:j=(j-1)+1:=by omega
      rw [E,advance_shift]
      exact J.2 _ (by omega)

def checkBlock (B n width:Nat) (w pd ld:Data) (b:Nat):Bool :=
  scan (chunk w b) (readVec pd width b) (readVec pd width ((b+1)%B)) ld width n 0 64

def potential (B width:Nat) (w pd:Data) (i:Nat) (a:Fin 4):Int :=
  let b:=(i/64)%B
  get (advance (chunk w b) (readVec pd width b) 0 (i%64)) a

theorem balance_of_blocks {B n width:Nat} {w pd ld:Data}
    (hB:0<B)
    (h:∀ b:Fin B,checkBlock B n width w pd ld b.val=true):
    ∀ s L (a b:Fin 4),occ (letter w (64*B)) a s L≤occ (letter w (64*B)) b s L+n := by
  apply bound_of_potential (letter w (64*B)) (potential B width w pd) (lo ld width n)
  · intro i a b
    let j:=(i/64)%B
    have hi:i%64<64:=Nat.mod_lt _ (by decide)
    have C:=scan_sound (h ⟨j,Nat.mod_lt _ hB⟩)
    have Hletter:(letter w (64*B) i).val=field (chunk w j) (i%64) 1 := local_eq _ _ _
    have E: ∀ a:Fin 4, potential B width w pd (i+1) a-potential B width w pd i a =
        (if letter w (64*B) i=a then 1 else 0)-(if letter w (64*B) i=0 then 1 else 0) := by
      intro a
      have J:=step_get (advance (chunk w j) (readVec pd width j) 0 (i%64)) (letter w (64*B) i) a
      rw [Hletter] at J
      by_cases H:i%64<63
      · have H1:(i+1)/64=i/64:=by omega
        have H2:(i+1)%64=i%64+1:=by omega
        simpa only [potential,H1,H2,advance,j,zero_add] using J
      · have H1:(i+1)/64=i/64+1:=by omega
        have H2:(i+1)%64=0:=by omega
        have H3:i%64+1=64:=by omega
        have H4:(i/64+1)%B=(j+1)%B:=by simp [j,Nat.mod_add_mod]
        simp only [potential,H1,H2,H4]
        rw [advance]
        have K:=C.1
        change advance (chunk w j) (readVec pd width j) 0 64=readVec pd width ((j+1)%B) at K
        have K' : advance (chunk w j) (readVec pd width j) 0 (i%64+1)=readVec pd width ((j+1)%B) := by rw [H3];exact K
        simp only [advance,zero_add] at K'
        rw [←K']
        simpa only [j,zero_add] using J
    have A:=E a
    have J:=E b
    omega
  · intro i a b
    let j:=(i/64)%B
    have C:=scan_sound (h ⟨j,Nat.mod_lt _ hB⟩)
    exact checkVec_sound (C.2 (i%64) (Nat.mod_lt _ (by decide))) a b
end FastBalance
#print axioms FastBalance.balance_of_blocks
