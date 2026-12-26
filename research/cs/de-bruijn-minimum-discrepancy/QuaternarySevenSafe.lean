import QuaternarySevenValid
import QuaternaryCoreSafe
namespace QuaternarySevenSafe
open Equiv Equiv.Perm QuaternaryRegister QuaternarySevenIndex QuaternarySevenStep QuaternarySevenValid
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem pure_word {n:Nat} (a:Fin 4):word (0,a,(0:Fin (n+1)))=fun _=>a := by
  funext i
  simp [word,translateQ,seed]

theorem old_word {n:Nat} (g:Fin 7) (hg:g.val<4) (q:Fin 4)(r:Fin (n+1)):
    word (g,q,r)=QuaternaryCoreIndex.word (⟨g.val,hg⟩,q,r) := by
  unfold word QuaternaryCoreIndex.word
  have E:seed n g=QuaternaryCoreIndex.seed n ⟨g.val,hg⟩:=by
    funext i
    simp [seed,QuaternaryCoreIndex.seed,hg,Nat.mod_eq_of_lt hg]
  rw [E]
theorem old_depth {n:Nat} (g:Fin 7) (hg:g.val<4) (q:Fin 4)(r:Fin (n+1)):
    depth (g,q,r)=QuaternaryCoreStep.depth (⟨g.val,hg⟩,q,r) := by
  fin_cases g <;> (try rfl) <;> norm_num at hg

theorem safe_pure {n:Nat} (hn:4≤n) (x:Ix n) (a:Fin 4) (h:word x=fun _=>a):
    depth x≠a := by
  have E:word x=word (0,a,(0:Fin (n+1))) := h.trans (pure_word a).symm
  have H:=words_injective hn E
  subst x
  have E:depth (0,a,(0:Fin (n+1)))=base 0 a:=by simp [depth,show 0≠n by omega]
  rw [E]
  fin_cases a <;> decide

theorem g6_pair {n:Nat} (hn:4≤n) (q:Fin 4)(r:Fin (n+1)):
    ¬(∀ i,word (6,q,r) i=1∨word (6,q,r) i=2) := by
  intro H
  have hr:=r.isLt
  have J:word (6,q,r) ⟨n-r.val,by omega⟩=3+q:=by
    rw [word_index]
    simp [seed,show n-r.val+r.val=n by omega,show n≠n-2 by omega]
  have HJ:=H ⟨n-r.val,by omega⟩
  rw [J] at HJ
  by_cases h:r.val=0
  · have E:r=0:=Fin.ext h
    subst r
    have K:word (6,q,(0:Fin (n+1))) (r2 n hn)=1+q:=by
      simp [word,seed,translateQ,r2]
    have HK:=H (r2 n hn)
    rw [K] at HK
    fin_cases q <;> simp_all
  · have K:word (6,q,r) ⟨n+1-r.val,by omega⟩=1+q:=by
      rw [word_index]
      simp [seed,show n+1-r.val+r.val=n+1 by omega,show 0≠n-2 by omega,show 0≠n by omega]
    have HK:=H ⟨n+1-r.val,by omega⟩
    rw [K] at HK
    fin_cases q <;> simp_all

theorem safe_pair {n:Nat} (hn:4≤n) (x:Ix n) :
    ((∀ i,word x i=0∨word x i=1)→¬(depth x=0∨depth x=1)) ∧
    ((∀ i,word x i=1∨word x i=2)→¬(depth x=1∨depth x=2)) := by
  rcases x with ⟨g,q,r⟩
  by_cases hg:g.val<4
  · rw [old_word g hg q r,old_depth g hg q r]
    exact QuaternaryCoreSafe.safe_pair (by omega) _
  · fin_cases g <;> (try (norm_num at hg))
    · simp [depth,base]
    · simp [depth,base]
    · constructor
      · intro _;simp [depth,base]
      · intro H;exact False.elim (g6_pair hn q r H)

end QuaternarySevenSafe
#print axioms QuaternarySevenSafe.safe_pair
