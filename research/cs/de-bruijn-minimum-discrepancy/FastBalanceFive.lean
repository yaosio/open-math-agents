import FastWindowCheckFive
import Mathlib.Tactic.FinCases
namespace FastBalanceFive
open ChunkedFinite FastWindowFive FiniteBalance N2Block
set_option maxHeartbeats 0

structure Vec where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def get (v:Vec) (a:Fin 5):Int :=
  if a=0 then 0 else if a=1 then v.a else if a=2 then v.b else if a=3 then v.c else v.d

def step (v:Vec) (x:Nat):Vec :=
  let d:Int:=if x=0 then 1 else 0
  ⟨v.a + (if x=1 then 1 else 0)-d,
   v.b + (if x=2 then 1 else 0)-d,
   v.c + (if x=3 then 1 else 0)-d,
   v.d + (if x=4 then 1 else 0)-d⟩

theorem step_get (v:Vec) (x:Fin 5) (a:Fin 5):
    get (step v x.val) a-get v a=(if x=a then 1 else 0)-(if x=0 then 1 else 0) := by
  fin_cases a <;> fin_cases x <;> simp [step,get]

def lower (ld:Data) (width a b:Nat):Int :=
  Int.ofNat (digit ld width (5*a+b))-Int.ofNat (2^(width-1))

def lo (ld:Data) (width n:Nat) (a b:Fin 5):Int :=
  if a=b then 0 else if a<b then lower ld width a.val b.val else -lower ld width b.val a.val-n

def checkVec (v:Vec) (ld:Data) (width n:Nat):Bool :=
  let test:=fun a b z=>decide (lower ld width a b≤z ∧ z≤lower ld width a b+n)
  test 0 1 (-v.a) && test 0 2 (-v.b) && test 0 3 (-v.c) && test 0 4 (-v.d) &&
  test 1 2 (v.a-v.b) && test 1 3 (v.a-v.c) && test 1 4 (v.a-v.d) &&
  test 2 3 (v.b-v.c) && test 2 4 (v.b-v.d) && test 3 4 (v.c-v.d)

theorem checkVec_sound {v:Vec} {ld:Data} {width n:Nat}
  (h:checkVec v ld width n=true) (a b:Fin 5):
  lo ld width n a b≤get v a-get v b ∧ get v a-get v b≤lo ld width n a b+n := by
  simp only [checkVec,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h01,h02⟩,h03⟩,h04⟩,h12⟩,h13⟩,h14⟩,h23⟩,h24⟩,h34⟩
  fin_cases a <;> fin_cases b <;> simp [lo,get] at * <;> omega

def readVec (d:Data) (width b:Nat):Vec :=
  let get:=fun i=> Int.ofNat (digit d width (4*b+i))-Int.ofNat (2^(width-1))
  ⟨get 0,get 1,get 2,get 3⟩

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
  scan (chunk w b) (readVec pd width b) (readVec pd width ((b+1)%B)) ld width n 0 125

def potential (B width:Nat) (w pd:Data) (i:Nat) (a:Fin 5):Int :=
  let b:=(i/125)%B
  get (advance (chunk w b) (readVec pd width b) 0 (i%125)) a

theorem balance_of_blocks {B n width:Nat} {w pd ld:Data}
    (hB:0<B)
    (h:∀ b:Fin B,checkBlock B n width w pd ld b.val=true):
    ∀ s L (a b:Fin 5),occ (letter5 w B) a s L≤occ (letter5 w B) b s L+n := by
  apply bound_of_potential (letter5 w B) (potential B width w pd) (lo ld width n)
  · intro i a b
    let j:=(i/125)%B
    have hi:i%125<125:=Nat.mod_lt _ (by decide)
    have C:=scan_sound (h ⟨j,Nat.mod_lt _ hB⟩)
    have Hletter:(letter5 w B i).val=field (chunk w j) (i%125) 1 := local_eq _ _ _
    have E: ∀ a:Fin 5, potential B width w pd (i+1) a-potential B width w pd i a =
        (if letter5 w B i=a then 1 else 0)-(if letter5 w B i=0 then 1 else 0) := by
      intro a
      have J:=step_get (advance (chunk w j) (readVec pd width j) 0 (i%125)) (letter5 w B i) a
      rw [Hletter] at J
      by_cases H:i%125<124
      · have H1:(i+1)/125=i/125:=by omega
        have H2:(i+1)%125=i%125+1:=by omega
        simpa only [potential,H1,H2,advance,j,zero_add] using J
      · have H1:(i+1)/125=i/125+1:=by omega
        have H2:(i+1)%125=0:=by omega
        have H3:i%125+1=125:=by omega
        have H4:(i/125+1)%B=(j+1)%B:=by simp [j,Nat.mod_add_mod]
        simp only [potential,H1,H2,H4]
        rw [advance]
        have K:=C.1
        change advance (chunk w j) (readVec pd width j) 0 125=readVec pd width ((j+1)%B) at K
        have K' : advance (chunk w j) (readVec pd width j) 0 (i%125+1)=readVec pd width ((j+1)%B) := by rw [H3];exact K
        simp only [advance,zero_add] at K'
        rw [←K']
        simpa only [j,zero_add] using J
    have A:=E a
    have J:=E b
    omega
  · intro i a b
    let j:=(i/125)%B
    have C:=scan_sound (h ⟨j,Nat.mod_lt _ hB⟩)
    exact checkVec_sound (C.2 (i%125) (Nat.mod_lt _ (by decide))) a b
end FastBalanceFive
#print axioms FastBalanceFive.balance_of_blocks
