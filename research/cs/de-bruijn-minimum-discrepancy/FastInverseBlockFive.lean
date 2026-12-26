import FastWindowCheckFive
namespace FastInverseBlockFive
open ChunkedFinite FastWindowFive FastWindowCheckFive
set_option maxHeartbeats 0

/-- Scan a whole radix-five block, shifting by one digit at a time.
    The two packed chunks are looked up only once per block. -/
def scan (x:Nat) (inv:Data) (iw n start:Nat) : Nat → Bool
 | 0 => true
 | t+1 => decide (digit inv iw (x % 5^n)=start) &&
      scan (x/5) inv iw n (start+1) t

theorem scan_sound {x:Nat} {inv:Data} {iw n start t:Nat}
    (h:scan x inv iw n start t=true) :
    ∀ j<t,digit inv iw (field x j n)=start+j := by
  induction t generalizing x start with
  | zero => simp
  | succ t ih =>
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at h
    intro j hj
    cases j with
    | zero => simpa [field] using h.1
    | succ j =>
      have a := ih h.2 j (by omega)
      unfold field at a ⊢
      rw [show 5^(j+1)=5*5^j by rw [Nat.pow_succ,Nat.mul_comm],←Nat.div_div_eq_div_mul]
      simpa only [Nat.add_assoc,Nat.add_comm 1 j] using a

def blockInv (n B iw:Nat) (w inv:Data) (b:Nat):Bool :=
  scan (pair (chunk w b) (chunk w ((b+1)%B))) inv iw n (125*b) 125

theorem inverse_of_blocks {n B iw:Nat} {w inv:Data}
    (hN:125*B=5^n)
    (h:∀ b:Fin B,blockInv n B iw w inv b.val=true) :
    ∀ i:Fin (5^n),invCheck n B iw w inv i.val=true := by
  intro i
  have hb : i.val/125<B := by
    have hi : i.val < 125*B := by simpa only [hN] using i.isLt
    omega
  have a := scan_sound (h ⟨i.val/125,hb⟩) (i.val%125) (by omega)
  have e : 125*(i.val/125)+i.val%125=i.val := Nat.div_add_mod i.val 125
  unfold invCheck window
  rw [Nat.mod_eq_of_lt hb,decide_eq_true_eq]
  exact a.trans e

end FastInverseBlockFive
#print axioms FastInverseBlockFive.scan_sound

#print axioms FastInverseBlockFive.inverse_of_blocks
