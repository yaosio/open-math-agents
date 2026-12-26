import Mathlib.Tactic
namespace CenteredChecksum
set_option maxHeartbeats 0

/-- Weight list entries by their zero-based positions. -/
def weighted : List Int→Int
| []=>0
| _::xs=>weighted xs+xs.sum

theorem weighted_append (a b:List Int):
    weighted (a++b)=weighted a+weighted b+(a.length:Int)*b.sum:=by
  induction a with
  | nil=>simp [weighted]
  | cons x xs ih=>
    simp only [List.cons_append,weighted,ih,List.sum_append,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem rotated_difference (a b:List Int):
    weighted (b++a)=weighted (a++b)+(a.length+b.length:Int)*a.sum-
      (a.length:Int)*(a++b).sum:=by
  rw [weighted_append,weighted_append,List.sum_append]
  push_cast
  ring

theorem checksum_rotate (d:List Int) (h:d.sum=(-1)) (r:Nat) (hr:r≤d.length):
    weighted (d.rotate r) % (d.length:Int) =
      (weighted d+r) % (d.length:Int):=by
  let a:=d.take r
  let b:=d.drop r
  have E:a++b=d:=List.take_append_drop r d
  have EL:a.length=r:=by simp [a,hr]
  have R:d.rotate r=b++a:=List.rotate_eq_drop_append_take hr
  rw [R,rotated_difference,E,h,EL]
  have Hlen:a.length+b.length=d.length:=by
    have H:=congrArg List.length E
    simpa using H
  have HH:(a.length+b.length:Int)=(d.length:Int):=by exact_mod_cast Hlen
  rw [EL] at HH
  rw [HH]
  have HH':weighted d+(d.length:Int)*a.sum-(r:Int)*(-1)=
      weighted d+r+(d.length:Int)*a.sum:=by ring
  rw [HH']
  exact Int.add_mul_emod_self_left _ _ _

/-- A sum-minus-one necklace has exactly one phase with weighted
checksum zero. The phase is obtained directly, with no lexicographic
rotation search or pairwise testing. -/
theorem unique_phase (d:List Int) (hn:0<d.length) (h:d.sum=(-1)):
    ∃! r:Fin d.length, weighted (d.rotate r.val) % (d.length:Int)=0:=by
  let q:=(-weighted d)%(d.length:Int)
  have Hq0:0≤q:=Int.emod_nonneg _ (by positivity)
  have Hq1:q<(d.length:Int):=Int.emod_lt_of_pos _ (by positivity)
  let r:Fin d.length:=⟨q.toNat,by omega⟩
  have R:(r.val:Int)=q:=by exact Int.toNat_of_nonneg Hq0
  have H:(weighted d+r.val)%(d.length:Int)=0:=by
    rw [R]
    dsimp [q]
    calc
      (weighted d + -weighted d % (d.length:Int)) % (d.length:Int)= (weighted d + -weighted d) % (d.length:Int):=by
        rw [Int.add_emod,Int.emod_emod,←Int.add_emod]
      _=0:=by simp
  refine ⟨r,?_,?_⟩
  · change weighted (d.rotate r.val) % (d.length:Int)=0
    rw [checksum_rotate d h r.val r.isLt.le]
    exact H
  · intro j Hj
    change weighted (d.rotate j.val) % (d.length:Int)=0 at Hj
    rw [checksum_rotate d h j.val j.isLt.le] at Hj
    apply Fin.ext
    have E:(j.val:Int)%(d.length:Int)=(r.val:Int)%(d.length:Int):=by
      have M:Int.ModEq (d.length:Int) (weighted d+j.val) (weighted d+r.val):=Hj.trans H.symm
      exact M.add_left_cancel' (weighted d)
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.isLt),
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast r.isLt)] at E
    omega

end CenteredChecksum
#print axioms CenteredChecksum.unique_phase
