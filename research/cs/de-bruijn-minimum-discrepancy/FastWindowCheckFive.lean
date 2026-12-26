import FastWindowFive
import ChunkedRange
namespace FastWindowCheckFive
open N2Block ChunkedFinite FastWindowFive ChunkedRange
set_option maxHeartbeats 0

def invCheck (n B iw:Nat) (w inv:Data) (i:Nat):Bool :=
  decide (digit inv iw (window w B i n)=i)

theorem db_of_inverse {n B iw:Nat} {w inv:Data}
    (hn:n≤125) (hN:125*B=5^n)
    (h:∀ i:Fin (5^n),invCheck n B iw w inv i.val=true):
    IsDeBruijn n 5 (letter5 w B) := by
  refine ⟨?_,?_⟩
  · intro i
    rw [←hN]
    exact letter5_periodic w B i
  · intro i j hi hj H
    have E:window w B i n=window w B j n:=window_congr hn (fun t ht=>H t ht)
    have A:=h ⟨i,hi⟩
    have B':=h ⟨j,hj⟩
    simp only [invCheck,decide_eq_true_eq] at A B'
    change digit inv iw (window w B i n)=i at A
    change digit inv iw (window w B j n)=j at B'
    rw [E,B'] at A
    exact A.symm
end FastWindowCheckFive
#print axioms FastWindowCheckFive.db_of_inverse
