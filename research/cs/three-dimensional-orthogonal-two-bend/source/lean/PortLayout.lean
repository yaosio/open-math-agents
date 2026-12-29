import PortFactors
import SlotOrder
import Mathlib.Tactic

namespace PortLayout
open Equiv
open PortFactors
variable {n : Nat}

set_option maxHeartbeats 1000000 in
/-- An arbitrary six-port matching (including dummy edges and loops) admits
a global ordered horizontal key and a signed vertical port at every end.
The slots at each vertex are one negative and one positive, then two negative and two positive. Opposite signs at different
vertices point toward one another in the natural vertex order. Only loops
have different keys at their ends (they represent contracted chains). -/
theorem layout (B : Perm (Port n)) (hb : Function.Involutive B) (hfb : ∀ x, B x ≠ x) :
    ∃ (c : Port n → Fin 3) (out sign : Port n → Bool) (xkey : Port n → Int),
    (∀ x, c (B x) = c x ∧ out (B x) = !out x) ∧
    (∀ x y, x.1 = y.1 → c x = c y → out x = out y → x = y) ∧
    (∀ x y, x.1 = y.1 → OrthSlot.group (c x) < OrthSlot.group (c y) → xkey x < xkey y) ∧
    (∀ x y, x.1 = y.1 → OrthSlot.group (c x) = OrthSlot.group (c y) →
      sign x = false → sign y = true → xkey x < xkey y) ∧
    (∀ x y, xkey x = xkey y → x = y ∨ x = B y) ∧
    (∀ x, x.1 ≠ (B x).1 → xkey x = xkey (B x)) ∧
    (∀ x, sign x = true → sign (B x) = false → x.1 ≤ (B x).1) ∧
    (∀ x y, x.1 = y.1 → c x = c y → out x ≠ out y → sign x ≠ sign y) := by
  classical
  obtain ⟨c,o,P,flip,step,ports⟩ := PortFactors.factors B hb hfb
  have hs : ∀ f : Fin 3, ∃ s : Fin n → Bool,
      ∀ x, s x = s (P f x) → s x = false ∧ P f x ≤ x := fun f => CycleSigns.signs (P f)
  choose s h using hs
  let sign (x : Port n) := OrthSlot.sign s (c x) x.1 (o x)
  let key (x : Port n) := OrthSlot.key P s (c x) x.1 (o x)
  let tail (x : Port n) := if o x then x else B x
  let code (x : Port n) : Int := 3*((tail x).1.val : Int)+(c x).val
  let X (x : Port n) : Int := 10*(n+1)*key x+code x
  have tail_out (x : Port n) : o (tail x) = true := by
    cases e : o x <;> simp [tail,e,(flip x).2]
  have tail_col (x : Port n) : c (tail x) = c x := by
    cases e : o x <;> simp [tail,e,(flip x).1]
  have tail_id (x : Port n) : tail (B x) = tail x := by
    cases e : o x <;> simp [tail,e,(flip x).2,hb x]
  have code_id (x : Port n) : code (B x) = code x := by simp [code,tail_id,(flip x).1]
  have code_bounds (x : Port n) : 0 ≤ code x ∧ code x < 3*(n:Int) := by
    have a := (tail x).1.isLt
    have b := (c x).isLt
    unfold code
    omega
  have code_unique {x y : Port n} (eq : code x = code y) : tail x = tail y := by
    have a := (c x).isLt
    have b := (c y).isLt
    have same : (tail x).1.val = (tail y).1.val ∧ (c x).val = (c y).val := by
      change 3*((tail x).1.val : Int)+(c x).val =
        3*((tail y).1.val : Int)+(c y).val at eq
      omega
    exact ports _ _ (Fin.ext same.1)
      ((tail_col x).trans ((Fin.ext same.2).trans (tail_col y).symm))
      ((tail_out x).trans (tail_out y).symm)
  have X_lt {x y : Port n} (lt : key x < key y) : X x < X y := by
    have a := code_bounds x
    have b := code_bounds y
    have p : 10*((n:Int)+1)*(key x+1) ≤ 10*((n:Int)+1)*key y :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    rw [mul_add,mul_one] at p
    change 10*((n:Int)+1)*key x+code x < 10*((n:Int)+1)*key y+code y
    omega
  have incoming (x : Port n) (hx : o x = false) :
      P (c x) (B x).1 = x.1 := by
    have h := step (B x) (by simp [(flip x).2,hx])
    rw [hb x,(flip x).1] at h
    exact h.symm
  refine ⟨c,o,sign,X,flip,ports,?_,?_,?_,?_,?_,?_⟩
  · intro x y v lt
    apply X_lt
    exact OrthSlot.group_lt P s _ _ _ _ _ _ lt
  · intro x y v same neg pos
    apply X_lt
    change OrthSlot.key P s (c x) x.1 (o x) < OrthSlot.key P s (c y) y.1 (o y)
    rw [← v]
    exact OrthSlot.order P s h _ _ _ _ _ neg (by simpa only [v] using pos) same
  · intro x y eq
    have e : key x = key y := by
      rcases lt_trichotomy (key x) (key y) with h|h|h
      · exact False.elim ((X_lt h).ne eq)
      · exact h
      · exact False.elim ((X_lt h).ne eq.symm)
    have ec : code x = code y := by
      change 10*((n:Int)+1)*key x+code x = 10*((n:Int)+1)*key y+code y at eq
      rw [e] at eq
      omega
    have t := code_unique ec
    cases hx : o x <;> cases hy : o y
    · exact Or.inl (B.injective (by simpa [tail,hx,hy] using t))
    · exact Or.inr (by
        have q : B x = y := by simpa [tail,hx,hy] using t
        rw [← q,hb x])
    · exact Or.inr (by simpa [tail,hx,hy] using t)
    · exact Or.inl (by simpa [tail,hx,hy] using t)
  · intro x ne
    have hx : key x = key (B x) := by
      cases e : o x
      · have q := incoming x e
        have ne' : P (c x) (B x).1 ≠ (B x).1 := by rwa [q]
        have k := OrthSlot.out_key P s (c x) (B x).1 ne'
        rw [q] at k
        simpa only [key,(flip x).1,(flip x).2,e,Bool.not_false] using k.symm
      · have q := step x e
        have neq : P (c x) x.1 ≠ x.1 := by rwa [← q,ne_comm]
        have k := OrthSlot.out_key P s (c x) x.1 neq
        rw [← q] at k
        simpa only [key,(flip x).1,(flip x).2,e,Bool.not_true] using k
    change 10*((n:Int)+1)*key x+code x = 10*((n:Int)+1)*key (B x)+code (B x)
    rw [hx,code_id]
  · intro x sp sn
    cases hx : o x
    · have q := incoming x hx
      have sp' : s (c x) x.1 = false := by simpa [sign,OrthSlot.sign,hx] using sp
      have sn' : s (c x) (B x).1 = false := by
        simpa [sign,OrthSlot.sign,(flip x).1,(flip x).2,hx] using sn
      have hh := (h (c x) (B x).1 (by rw [q,sn',sp'])).2
      rwa [q] at hh
    · have q := step x hx
      have sp' : s (c x) x.1 = true := by simpa [sign,OrthSlot.sign,hx] using sp
      have sn' : s (c x) (B x).1 = true := by
        simpa [sign,OrthSlot.sign,(flip x).1,(flip x).2,hx] using sn
      have hh := (h (c x) x.1 (by rw [← q,sp',sn'])).1
      rw [sp'] at hh
      contradiction
  · intro x y hv hc hn eq
    have q : s (c x) x.1 = s (c y) y.1 := by rw [hv,hc]
    cases hx : o x <;> cases hy : o y
    · exact hn (hx.trans hy.symm)
    · change OrthSlot.sign s (c x) x.1 (o x) = OrthSlot.sign s (c y) y.1 (o y) at eq
      simp only [OrthSlot.sign,hx,hy,if_false,if_true,q] at eq
      cases hs : s (c y) y.1 <;> simp [hs] at eq
    · change OrthSlot.sign s (c x) x.1 (o x) = OrthSlot.sign s (c y) y.1 (o y) at eq
      simp only [OrthSlot.sign,hx,hy,if_false,if_true,q] at eq
      cases hs : s (c y) y.1 <;> simp [hs] at eq
    · exact hn (hx.trans hy.symm)

#print axioms layout
end PortLayout
