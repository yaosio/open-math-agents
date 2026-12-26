import FastWindow
import ChunkedRange
namespace FastWindowCheck
open N2Block ChunkedFinite FastWindow ChunkedRange
set_option maxHeartbeats 0

def invCheck (n B:Nat) (w inv:Data) (i:Nat):Bool :=
  decide (digit inv (2*n) (window w B i n)=i)

theorem db_of_inverse {n B:Nat} {w inv:Data}
    (hn:n≤64) (hN:64*B=4^n)
    (h:∀ i:Fin (4^n),invCheck n B w inv i.val=true):
    IsDeBruijn n 4 (letter w (4^n)) := by
  refine ⟨?_,?_⟩
  · intro i
    unfold letter
    simp [Nat.add_mod_right]
  · intro i j hi hj H
    have E:window w B i n=window w B j n:=window_congr hn (fun t ht=>by simpa only [hN] using H t ht)
    have A:=h ⟨i,hi⟩
    have B':=h ⟨j,hj⟩
    simp only [invCheck,decide_eq_true_eq] at A B'
    change digit inv (2*n) (window w B i n)=i at A
    change digit inv (2*n) (window w B j n)=j at B'
    rw [E,B'] at A
    exact A.symm
end FastWindowCheck
#print axioms FastWindowCheck.db_of_inverse
