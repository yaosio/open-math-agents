import QuaternaryForced
import QuaternaryExtension
import QuaternaryDelta
namespace QuaternaryMarker
open Equiv Equiv.Perm QuaternaryRegister QuaternaryForced QuaternaryGreedy QuaternaryExtension QuaternaryDelta
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def Mark {n:Nat} (s:State n) (j:Fin (n+1)) : Prop :=
  j≠0 ∧ s (Fin.last n)=0 ∧ s j=2 ∧ ∀ i,i≠j→s i=0∨s i=1

theorem marker_unique_pos {n:Nat} {s:State n} {j k:Fin (n+1)} (h:Mark s j) (hk:s k=2) : k=j := by
  by_contra H
  rcases h.2.2.2 k H with E|E <;> rw [hk] at E <;> contradiction

theorem marker_not3 {n:Nat} {s:State n} {j:Fin (n+1)} (h:Mark s j) (i:Fin (n+1)) : s i≠3 := by
  by_cases E:i=j
  · subst i;rw [h.2.2.1];decide
  · rcases h.2.2.2 i E with H|H <;> rw [H] <;> decide

theorem marker_last_ne {n:Nat} {s:State n} {j:Fin (n+1)} (h:Mark s j) : j≠Fin.last n := by
  intro E
  have J:=h.2.2.1
  rw [E,h.2.1] at J
  contradiction

theorem shift_at {n:Nat} (s:State n) (r:Nat) (hr:r<n+1) (q:Fin 4) (i:Fin (n+1)) :
    translateQ ((F n^r) s) q i =
    if h:i.val+r<n+1 then s ⟨i.val+r,h⟩+q else s ⟨i.val+r-(n+1),by have hi:=i.isLt;omega⟩+1+q := by
  rw [translateQ,pow_index s r (by omega)]
  split <;> rfl

theorem shift_suffix {n:Nat} (s:State n) (r:Nat) (hr:r<n+1) (q:Fin 4) (k:Fin (n+1)) (hk:r≤k.val) :
    translateQ ((F n^r) s) q ⟨k.val-r,by have hi:=k.isLt;omega⟩=s k+q := by
  rw [shift_at s r hr q]
  have H:k.val-r+r=k.val:=by omega
  rw [dif_pos (by have hi:=k.isLt;change k.val-r+r<n+1;omega)]
  apply congrArg (fun a:Fin 4=>a+q)
  apply congrArg s
  exact Fin.ext H

theorem shift_prefix {n:Nat} (s:State n) (r:Nat) (hr:r<n+1) (q:Fin 4) (k:Fin (n+1)) (hk:k.val<r) :
    translateQ ((F n^r) s) q ⟨n+1-r+k.val,by omega⟩=s k+1+q := by
  rw [shift_at s r hr q]
  rw [dif_neg (by change ¬(n+1-r+k.val)+r<n+1;omega)]
  congr 1
  apply congrArg (fun a:Fin 4=>a+1)
  apply congrArg s
  apply Fin.ext; simp; omega

theorem marker_from_binary_impossible {n:Nat} {s t:State n} {j:Fin (n+1)}
    (hs:BinaryRep s) (ht:Mark t j) (r:Nat) (hr:r<n+1) (q:Fin 4)
    (H:t=translateQ ((F n^r) s) q) : False := by
  by_cases h0:r=0
  · subst r
    have Q:q=0:=by
      have K:=ht.2.1
      rw [H] at K
      simpa [translateQ,hs.2.1] using K
    have E:t j=s j:=by rw [H,Q];simp [translateQ]
    rw [ht.2.2.1] at E
    rcases hs.1 j with K|K <;> rw [K] at E <;> contradiction
  · let z:Fin (n+1):=⟨r-1,by omega⟩
    have L:t (Fin.last n)=s z+1+q:=by
      rw [H,shift_at s r hr q]
      simp [show ¬n+r<n+1 by omega,show n+r-(n+1)=r-1 by omega,z]
    have K:=ht.2.1
    rw [L] at K
    have HQ:q=2∨q=3:=by
      rcases hs.1 z with E|E <;> rw [E] at K <;> fin_cases q <;> simp_all
    let k:Fin (n+1):=⟨n-r,by omega⟩
    have E:t k=q:=by
      rw [H,shift_at s r hr q]
      simp [k,show n-r+r=n by omega]
      exact hs.2.1
    rcases HQ with hq|hq
    · have J:k=j:=marker_unique_pos ht (E.trans hq)
      have hj:k≠0:=J ▸ ht.1
      have hrn:r<n:=by
        by_contra! h
        apply hj
        apply Fin.ext
        change n-r=0
        omega
      -- Every member of the surviving suffix is 2 or 3. The last zero
      -- gives 2; the first suffix letter is another 2 or a forbidden 3.
      have hkk:k≠0:=hj
      have T0:t 0=s ⟨r,hr⟩+q:=by
        rw [H,shift_at s r hr q]
        simp [hr]
      rcases hs.1 ⟨r,hr⟩ with V|V
      · have W:t 0=2:=by rw [T0,V,hq];decide
        exact ht.1 (marker_unique_pos ht W).symm
      · have W:t 0=3:=by rw [T0,V,hq];decide
        exact marker_not3 ht 0 W
    · exact marker_not3 ht k (E.trans hq)

theorem marker_free {n:Nat} {s:State n} {j:Fin (n+1)} (h:Mark s j)
    (hroot:¬(F n).SameCycle s (root n)) : Free s := by
  intro t hst a
  refine ⟨?_,?_,?_⟩
  · intro b E
    have hP:(F n).SameCycle (root n) t:=by
      rw [E]
      have H:=translate_cycle (root n) b
      have J:translateQ (root n) b=(fun _=>b):=by funext i;simp [translateQ,root]
      rwa [J] at H
    exact False.elim (hroot (hst.trans hP.symm))
  · intro B
    obtain ⟨u,htu,hu⟩:=find_rep t B (fun H=>hroot (hst.trans H))
    obtain ⟨r,hr⟩:=(hst.trans htu).symm.exists_nat_pow_eq
    exact False.elim (marker_from_binary_impossible hu h (r%(n+1)) (Nat.mod_lt _ (by omega)) _
      (hr.symm.trans (pow_form u r)))
  · intro B
    let z:=translateQ t 3
    have hz:(F n).SameCycle s z:=hst.trans (translate_cycle t 3)
    have B':∀ i,z i=0∨z i=1:=by
      intro i
      rcases B i with E|E <;> simp [z,translateQ,E]
    obtain ⟨u,htu,hu⟩:=find_rep z B' (fun H=>hroot (hz.trans H))
    obtain ⟨r,hr⟩:=(hz.trans htu).symm.exists_nat_pow_eq
    exact False.elim (marker_from_binary_impossible hu h (r%(n+1)) (Nat.mod_lt _ (by omega)) _
      (hr.symm.trans (pow_form u r)))
end QuaternaryMarker
#print axioms QuaternaryMarker.marker_free
