import QuaternaryCodes
import QuaternaryCoreClassify
namespace QuaternaryBoundarySeed
open Equiv Equiv.Perm QuaternaryRegister QuaternaryDelta QuaternarySpineEdges QuaternaryPatternLocal QuaternaryShort QuaternaryBoundaryEdges QuaternaryCodes QuaternaryCoreClassify QuaternaryMarker QuaternaryForced
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def bSeed (b:Fin 17):List (Fin 4):=
  ![[2,1],[1,3,0,1],[2,1,3,0,1],[2,1,3,1],[2,2,3,1],[2,2,1],
    [3,2,1],[3,2,3,1],[2,3,2,3,1],[2,2,2,3,1],[2,2,2,1],[3,3,1],
    [1,0,0,3,1],[3,0,0,3,1],[1,2,0,3,1],[2,0,3,1],[3,0,3,1]] b

def bWord (n:Nat) (b:Fin 17):State n:=tailD n (bSeed b)

theorem bseed_len (b:Fin 17):(bSeed b).length≤5:=by fin_cases b <;> decide
theorem bseed_nonempty (b:Fin 17):0<(bSeed b).length:=by fin_cases b <;> decide

def deltaList (xs:List (Fin 4)):List (Fin 4):=List.zipWith (·-·) (0::xs) xs

theorem deltaList_len (xs:List (Fin 4)) : (deltaList xs).length=xs.length:=by simp [deltaList,List.length_zipWith,Nat.min_eq_right]

theorem deltaList_at0 {xs:List (Fin 4)} (h:0<xs.length):
    (deltaList xs).getD 0 0=0-xs.getD 0 0:=by
  unfold deltaList List.getD
  rw [List.getElem?_zipWith,List.getElem?_cons_zero,List.getElem?_eq_getElem h]
  rfl

theorem deltaList_at {xs:List (Fin 4)} {i:Nat} (h:i+1<xs.length):
    (deltaList xs).getD (i+1) 0=xs.getD i 0-xs.getD (i+1) 0:=by
  unfold deltaList List.getD
  rw [List.getElem?_zipWith,List.getElem?_cons_succ,List.getElem?_eq_getElem (by omega:i<xs.length),List.getElem?_eq_getElem h]
  rfl

theorem delta_tail {n:Nat} (hn:8≤n) (xs:List (Fin 4)) (hp:0<xs.length) (hl:xs.length≤5)
    (Hlast:xs.getD (xs.length-1) 0=1):
    delta (tailD n xs)=tailD n (deltaList xs):=by
  funext i
  have hi:=i.isLt
  rw [QuaternarySupport.delta_cyclic (by omega)]
  unfold tailD
  rw [deltaList_len,valm hn]
  by_cases H:i.val=0
  · have E:i=0:=Fin.ext H
    rw [if_pos H,if_pos E]
    rw [if_neg (by omega:¬n+xs.length<n+1),if_pos (by omega:i.val+xs.length<n+1),if_pos (by omega:i.val+xs.length<n+1)]
    -- first term is the final seed digit
    rw [show n+xs.length-(n+1)=xs.length-1 by omega,Hlast]
    decide
  · rw [if_neg H,if_neg (fun E=>H (congrArg Fin.val E))]
    rw [sub_zero]
    by_cases J:i.val+xs.length<n+1
    · rw [if_pos J,if_pos J,if_pos (by omega)]
      decide
    · rw [if_neg J,if_neg J]
      by_cases A:i.val+xs.length=n+1
      · rw [if_pos (by omega)]
        rw [show i.val+xs.length-(n+1)=0 by omega]
        exact (deltaList_at0 hp).symm
      · rw [if_neg (by omega)]
        let j:=i.val+xs.length-(n+1)
        have hJ:1≤j:=by dsimp [j];omega
        have hj:j<xs.length:=by dsimp [j];omega
        rw [show i.val-1+xs.length-(n+1)=j-1 by dsimp [j];omega]
        change xs.getD (j-1) 0-xs.getD j 0=(deltaList xs).getD j 0
        have T:=deltaList_at (xs:=xs) (i:=j-1) (by omega)
        rw [show j-1+1=j by omega] at T
        exact T.symm

theorem bword_delta {n:Nat} (hn:8≤n) (b:Fin 17):
    delta (bWord n b)=tailD n (bCode b):=by
  have Hlast:(bSeed b).getD ((bSeed b).length-1) 0=1:=by fin_cases b <;> decide
  rw [bWord,delta_tail hn _ (bseed_nonempty b) (bseed_len b) Hlast]
  have E:deltaList (bSeed b)=bCode b:=by fin_cases b <;> decide
  rw [E]

theorem bword_want {n:Nat} (hn:8≤n) (b:Fin 17):BoundaryWant (bWord n b) (bColor b):=by
  refine ⟨b,?_,rfl⟩
  rw [bword_delta hn]
  exact tail_short_cycle hn _ (bCode_short b)

theorem short_same_to_F {n:Nat} (hn:0<n) {s t:State n} (h:(R n).SameCycle (delta s) (delta t)):
    (F n).SameCycle s t:=by
  obtain ⟨r,hr⟩:=h.exists_nat_pow_eq
  exact same_of_delta hn hr.symm

theorem boundary_to_bword {n:Nat} (hn:8≤n) {s:State n} {c:Fin 4} (H:BoundaryWant s c):
    ∃ b:Fin 17,(F n).SameCycle s (bWord n b) ∧ c=bColor b:=by
  obtain ⟨b,h,hc⟩:=H
  refine ⟨b,?_,hc⟩
  apply short_same_to_F (by omega)
  rw [bword_delta hn]
  exact h.trans (tail_short_cycle hn _ (bCode_short b)).symm

theorem boundary_phase_cut {n:Nat} (hn:8≤n) (b:Fin 17) (r:Nat) (hr:r<n+1) (q:Fin 4)
    (H:Admissible (translateQ ((F n^r) (bWord n b)) q)) :
    r=0∨n+1-(bSeed b).length≤r := by
  by_contra! A
  have Hlen:=bseed_len b
  have hpos:=bseed_nonempty b
  have L:translateQ ((F n^r) (bWord n b)) q (Fin.last n)=1+q:=by
    rw [shift_at (bWord n b) r hr q]
    simp only [Fin.val_last]
    rw [dif_neg (by omega)]
    unfold bWord tailD
    simp only [Fin.val_mk]
    rw [if_pos (by omega),zero_add]
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  have E:translateQ ((F n^r) (bWord n b)) q 0=3:=by
    rw [shift_at (bWord n b) r hr q]
    simp only [Fin.val_zero,zero_add]
    rw [dif_pos hr]
    unfold bWord tailD
    simp only [Fin.val_mk]
    rw [if_pos (by omega),zero_add,Q]
  exact H.2.1 0 E

end QuaternaryBoundarySeed
#print axioms QuaternaryBoundarySeed.bword_delta
#print axioms QuaternaryBoundarySeed.boundary_phase_cut
