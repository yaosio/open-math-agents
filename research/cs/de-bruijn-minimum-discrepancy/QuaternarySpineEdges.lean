import QuaternarySpineSafe
namespace QuaternarySpineEdges
open Equiv Equiv.Perm QuaternaryRegister QuaternaryGreedy QuaternaryExtension QuaternaryDelta QuaternaryEditReach QuaternarySupport QuaternarySparse QuaternaryProper QuaternaryForced QuaternaryMarker QuaternaryMarkerUnique QuaternaryColorAssign QuaternaryPattern QuaternaryPatternLocal QuaternaryPatternUnique QuaternarySpineSafe QuaternaryFixed QuaternarySort
set_option maxHeartbeats 0

def baseD (n v:Nat):State n:=fun i=>if i.val=0 then 2 else if i.val=v then 1 else 0

def pos (n v:Nat) (h:v<n+1):Fin (n+1):=⟨v,h⟩

theorem delta_sorted {n w:Nat} (hn:8≤n) (hw:0<w) (hwn:w≤n) :
    delta (sortedWord n w)=baseD n w:=by
  funext i
  have hiBound:=i.isLt
  have hi:=i.isLt
  rw [delta_cyclic (by omega)]
  unfold baseD sortedWord
  rw [valm hn]
  by_cases H:i.val=0
  · have I:i=0:=Fin.ext H
    rw [if_pos H,if_pos H,if_pos I]
    simp [H,hw,show ¬n<w by omega] <;> decide
  · rw [if_neg H,if_neg H,if_neg (fun E=>H (congrArg Fin.val E))]
    by_cases E:i.val=w
    · simp [E,hw]
    · rw [if_neg E]
      by_cases J:i.val<w
      · rw [if_pos (by omega),if_pos J]
        decide
      · rw [if_neg (by omega),if_neg J]
        decide

theorem reach_delta {n:Nat} (hn:0<n) {D:CoreSpec n} {d:State n→Fin 4}
    (hd:∀ x∉D.core,d (F n x)=d x)
    {s t:State n} {i:Fin (n+1)} {e:Fin 4} {r:Nat}
    (hs:s∉D.core) (ht:t∉D.core) (H:delta t=(R n^r) (editAt (delta s) i e))
    (HC:d s-d t=e) (R:Reach D d s):Reach D d t := by
  let u:=changeAt s i e
  have E:delta t=(QuaternaryDelta.R n^r) (delta u):=by rw [delta_edit hn];exact H
  have J:(F n).SameCycle u t:=same_of_delta hn E
  have hu:u∉D.core:=fun h=>ht ((same_mem D.stable J).1 h)
  have K:d u=d t:=same_depth_of_stable hd hu J
  exact Reach.orbit (reach_change hd hs hu (by rw [←K] at HC;exact HC) R) J

-- Explicit difference-word identities for the periodic spine.
theorem startA {n w:Nat} (hn:8≤n) (hw:3≤w) (hwn:w≤n-3):
    editAt (baseD n w) 0 1=spineD n 0 w:=by
  funext i
  have hiBound:=i.isLt
  have I:i=0↔i.val=0:=⟨fun E=>congrArg Fin.val E,fun E=>Fin.ext E⟩
  have J:i=1↔i.val=1:=by
    have K:(1:Fin (n+1)).val=1:=by change 1%(n+1)=1;exact Nat.mod_eq_of_lt (by omega)
    constructor
    · intro H;rw [H,K]
    · intro H;exact Fin.ext (H.trans K.symm)
  simp only [editAt,zero_add,I,J,baseD,spineD,if_pos rfl]
  split_ifs <;> first | omega | decide

theorem shiftA {n v:Nat} (hn:8≤n) (hv:3≤v) (hvn:v≤n-2):
    editAt (spineD n 0 v) (pos n v (by omega)) 1=spineD n 0 (v+1):=by
  funext i
  have hiBound:=i.isLt
  have E:i=pos n v (by omega)↔i.val=v:=⟨fun H=>congrArg Fin.val H,fun H=>Fin.ext H⟩
  have E':i=pos n v (by omega)+1↔i.val=v+1:=by
    rw [←Fin.val_inj,val1 hn]
    simp [pos,show v≠n by omega]
  simp only [editAt,E,E',spineD,show (0:Fin 3)=0 from rfl,if_true]
  split_ifs <;> first | omega | decide

theorem endA {n w:Nat} (hn:8≤n) (hw:3≤w) (hwn:w≤n-3):
    (R n^1) (editAt (spineD n 0 (w+2)) 0 1)=baseD n (w+1):=by
  funext i
  have hiBound:=i.isLt
  rw [R_fin_index]
  have E:(⟨1%(n+1),Nat.mod_lt _ (by omega)⟩:Fin (n+1))=1:=rfl
  rw [E]
  have I:i+1=0↔i.val=n:=by
    constructor
    · intro H
      have K:=congrArg Fin.val H
      rw [val1 hn] at K
      change (if i.val=n then 0 else i.val+1)=0 at K
      by_cases E:i.val=n
      · exact E
      · rw [if_neg E] at K;omega
    · intro H
      apply Fin.ext
      rw [val1 hn,if_pos H]
      rfl
  have J:i+1=1↔i.val=0:=by
    have L:(1:Fin (n+1)).val=1:=by change 1%(n+1)=1;exact Nat.mod_eq_of_lt (by omega)
    constructor
    · intro H
      have K:=congrArg Fin.val H
      rw [val1 hn,L] at K
      by_cases E:i.val=n
      · rw [if_pos E] at K;omega
      · rw [if_neg E] at K;omega
    · intro H
      apply Fin.ext
      rw [val1 hn,L,if_neg (by omega),H]
  simp only [editAt,zero_add,I,J,spineD,if_pos rfl,baseD,val1 hn]
  by_cases H:i.val=n
  · simp [H,show n≠0 by omega,show n≠w+1 by omega]
  · by_cases H0:i.val=0
    · simp [H,H0,show w+1≠0 by omega,show (0:Nat)≠n by omega]
    · simp only [if_neg H,if_neg H0,show i.val+1≠0 by omega,show i.val+1≠1 by omega,false_or,show i.val+1=w+2↔i.val=w+1 by omega,if_true]


theorem startB {n w:Nat} (hn:8≤n) (hw:3≤w) (hwn:w≤n-3):
    editAt (baseD n w) (pos n w (by omega)) 3=spineD n 1 w:=by
  funext i
  have hiBound:=i.isLt
  have E:i=pos n w (by omega)↔i.val=w:=⟨fun H=>congrArg Fin.val H,fun H=>Fin.ext H⟩
  have E':i=pos n w (by omega)+1↔i.val=w+1:=by
    rw [←Fin.val_inj,val1 hn]
    simp [pos,show w≠n by omega]
  simp only [editAt,E,E',baseD,spineD,show (1:Fin 3)≠0 by decide,if_false,show (1:Fin 3)=1 from rfl,if_true,show (1:Fin 3)≠2 by decide,and_false,show (2:Fin 3)≠0 by decide,show (2:Fin 3)=2 from rfl,show (2:Fin 3)≠1 by decide,and_true]
  split_ifs <;> first | omega | decide

theorem shiftBC {n v:Nat} (hn:8≤n) (hv:4≤v) (hvn:v≤n-3) (g:Fin 3) (hg:g≠0):
    (R n^1) (editAt (spineD n g v) 0 2)=spineD n g (v-1):=by
  funext i
  have hiBound:=i.isLt
  rw [R_fin_index]
  have E:(⟨1%(n+1),Nat.mod_lt _ (by omega)⟩:Fin (n+1))=1:=rfl
  rw [E]
  have I:i+1=0↔i.val=n:=by
    constructor
    · intro H
      have K:=congrArg Fin.val H
      rw [val1 hn] at K
      change (if i.val=n then 0 else i.val+1)=0 at K
      by_cases E:i.val=n
      · exact E
      · rw [if_neg E] at K;omega
    · intro H
      apply Fin.ext
      rw [val1 hn,if_pos H]
      rfl
  have J:i+1=1↔i.val=0:=by
    have L:(1:Fin (n+1)).val=1:=by change 1%(n+1)=1;exact Nat.mod_eq_of_lt (by omega)
    constructor
    · intro H
      have K:=congrArg Fin.val H
      rw [val1 hn,L] at K
      by_cases E:i.val=n
      · rw [if_pos E] at K;omega
      · rw [if_neg E] at K;omega
    · intro H
      apply Fin.ext
      rw [val1 hn,L,if_neg (by omega),H]
  fin_cases g <;> (try contradiction)
  all_goals simp only [editAt,zero_add,I,J,spineD,val1 hn,show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide,if_false,show (1:Fin 3)=1 from rfl,if_true,show (1:Fin 3)≠2 by decide,and_false,show (2:Fin 3)=2 from rfl,show (2:Fin 3)≠1 by decide,and_true]
  all_goals by_cases H:i.val=n
  all_goals (try (simp [H,show n≠0 by omega,show n≠v-1 by omega,show n≠v-1+1 by omega,show n≠v-1+2 by omega];done))
  all_goals by_cases H0:i.val=0
  all_goals simp [H,H0,hg,show (0:Nat)≠n by omega,show v-1≠0 by omega,show v-1+1≠0 by omega,show v-1+2≠0 by omega,show 1≠v by omega,show 1≠v+1 by omega,show 1≠v+2 by omega,show i.val+1≠0 by omega,show i.val+1=v↔i.val=v-1 by omega,show i.val+1=v+1↔i.val=v-1+1 by omega,show i.val+1=v+2↔i.val=v-1+2 by omega,show v-1+1=v by omega,show v-1+2=v+1 by omega]
  all_goals omega


theorem BC {n v:Nat} (hn:8≤n) (hv:3≤v) (hvn:v≤n-3):
    editAt (spineD n 1 v) (pos n (v+1) (by omega)) 1=spineD n 2 v:=by
  funext i
  have hiBound:=i.isLt
  have E:i=pos n (v+1) (by omega)↔i.val=v+1:=⟨fun H=>congrArg Fin.val H,fun H=>Fin.ext H⟩
  have E':i=pos n (v+1) (by omega)+1↔i.val=v+2:=by
    rw [←Fin.val_inj,val1 hn]
    simp [pos,show v+1≠n by omega]
  simp only [editAt,E,E',spineD,show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide,if_false,show (1:Fin 3)=1 from rfl,if_true,show (1:Fin 3)≠2 by decide,and_false,show (2:Fin 3)=2 from rfl,show (2:Fin 3)≠1 by decide,and_true]
  split_ifs <;> first | omega | decide

theorem endC {n v:Nat} (hn:8≤n) (hv:3≤v) (hvn:v≤n-3):
    editAt (spineD n 2 v) (pos n v (by omega)) 2=baseD n (v+2):=by
  funext i
  have hiBound:=i.isLt
  have E:i=pos n v (by omega)↔i.val=v:=⟨fun H=>congrArg Fin.val H,fun H=>Fin.ext H⟩
  have E':i=pos n v (by omega)+1↔i.val=v+1:=by
    rw [←Fin.val_inj,val1 hn]
    simp [pos,show v≠n by omega]
  simp only [editAt,E,E',baseD,spineD,show (1:Fin 3)≠0 by decide,if_false,show (1:Fin 3)=1 from rfl,if_true,show (1:Fin 3)≠2 by decide,and_false,show (2:Fin 3)≠0 by decide,show (2:Fin 3)=2 from rfl,show (2:Fin 3)≠1 by decide,and_true]
  split_ifs <;> first | omega | decide
end QuaternarySpineEdges
#print axioms QuaternarySpineEdges.startA
#print axioms QuaternarySpineEdges.endC
