import QuaternaryMarkerUnique
import QuaternarySevenCore
import QuaternaryEditReach
namespace QuaternaryColorAssign
open Equiv Equiv.Perm QuaternaryRegister QuaternaryForced QuaternaryGreedy QuaternaryExtension QuaternaryDelta QuaternaryMarker QuaternaryMarkerUnique QuaternaryFixed QuaternaryEditReach
set_option maxHeartbeats 0

noncomputable def before {n:Nat} (j:Fin (n+1)) : Fin (n+1) := ⟨j.val-1,by have h:=j.isLt;omega⟩

noncomputable def markColor {n:Nat} (s:State n) (j:Fin (n+1)) : Fin 4 := by
  classical
  exact if dense s then 2 else 2-s (before j)

theorem sparse_not_dense {n:Nat} (hn:3≤n) {s:State n} (h:sparse s) : ¬dense s := by
  intro H
  have E:=h 0
  have K:=H 0
  simp [show 0≠n by omega,show 0≠n-1 by omega] at E K
  rw [E] at K
  contradiction

theorem sparse_color {n:Nat} (hn:3≤n) {s:State n} {j:Fin (n+1)} (hs:Mark s j) (H:sparse s) :
    markColor s j=2 := by
  classical
  unfold markColor
  rw [if_neg (sparse_not_dense hn H)]
  have J:j.val=1:=by
    have E:=H j;rw [hs.2.2.1] at E
    split_ifs at E with h
    · exact h
    · contradiction
  have Z:before j=0:=by apply Fin.ext; simp [before,J]
  rw [Z,H]
  simp

theorem markColor_same {n:Nat} (hn:3≤n) {s t:State n} {j k:Fin (n+1)}
    (hs:Mark s j) (ht:Mark t k) (H:(F n).SameCycle s t) :
    markColor s j=markColor t k := by
  classical
  rcases marker_cases hn hs ht H with E|⟨Hs,Ht⟩|⟨Hs,Ht⟩
  · subst t
    have J:k=j:=marker_unique_pos hs ht.2.2.1
    rw [J]
  · rw [sparse_color hn hs Hs]
    simp [markColor,Ht]
  · rw [sparse_color hn ht Ht]
    simp [markColor,Hs]

theorem noncore_no_pure {n:Nat} {D:CoreSpec n} {s:State n} (h:s∉D.core) (a:Fin 4) : s≠fun _=>a := by
  intro E
  have H:(F n).SameCycle (root n) s:=by
    rw [E]
    have J:translateQ (root n) a=(fun _=>a):=by funext i;simp [translateQ,root]
    rw [←J];exact translate_cycle _ _
  exact h ((same_mem D.stable H).1 D.root_mem)

theorem noncore_safe3 {n:Nat} {D:CoreSpec n} {s:State n} (h:s∉D.core) : Safe s 3 := by
  refine ⟨fun a E=>False.elim (noncore_no_pure h a E),?_,?_⟩ <;> intro H <;> decide

theorem nonfree_binary {n:Nat} {D:CoreSpec n} {s:State n} (h:s∉D.core) (hF:¬Free s) :
    ∃ t,(F n).SameCycle s t∧BinaryRep t := by
  classical
  have hr:¬(F n).SameCycle s (root n):=fun H=>h ((same_mem D.stable H).2 D.root_mem)
  by_contra! hn
  apply hF
  intro t H a
  have ht:t∉D.core:=fun Ht=>h ((same_mem D.stable H).2 Ht)
  refine ⟨fun b E=>False.elim (noncore_no_pure ht b E),?_,?_⟩
  · intro B
    obtain ⟨u,hu,hb⟩:=find_rep t B (fun E=>hr (H.trans E))
    exact False.elim (hn u (H.trans hu) hb)
  · intro B
    let z:=translateQ t 3
    have hz:(F n).SameCycle s z:=H.trans (translate_cycle t 3)
    have B':∀ i,z i=0∨z i=1:=by intro i;rcases B i with E|E <;> simp [z,translateQ,E]
    obtain ⟨u,hu,hb⟩:=find_rep z B' (fun E=>hr (hz.trans E))
    exact False.elim (hn u (hz.trans hu) hb)

def Wants {n:Nat} (Extra:State n→Fin 4→Prop) (s:State n) (c:Fin 4) : Prop :=
  (BinaryRep s∧c=3)∨(∃ j,Mark s j∧c=markColor s j)∨Extra s c

def OrbitWant {n:Nat} (Extra:State n→Fin 4→Prop) (s:State n) (c:Fin 4) : Prop :=
  ∃ t,(F n).SameCycle s t∧Wants Extra t c

noncomputable def color {n:Nat} (D:CoreSpec n) (Extra:State n→Fin 4→Prop) (s:State n) : Fin 4 := by
  classical
  exact if s∈D.core then D.d s else if h:∃ c,OrbitWant Extra s c then h.choose else 3

theorem orbitWant_same {n:Nat} {Extra:State n→Fin 4→Prop} {s t:State n} (h:(F n).SameCycle s t) (c:Fin 4) :
    OrbitWant Extra s c↔OrbitWant Extra t c := by
  constructor
  · rintro ⟨u,hu,hw⟩; exact ⟨u,h.symm.trans hu,hw⟩
  · rintro ⟨u,hu,hw⟩; exact ⟨u,h.trans hu,hw⟩

def Consistent {n:Nat} (D:CoreSpec n) (Extra:State n→Fin 4→Prop) : Prop :=
  ∀ s∉D.core,∀ a b,OrbitWant Extra s a→OrbitWant Extra s b→a=b

theorem color_spec {n:Nat} {D:CoreSpec n} {Extra:State n→Fin 4→Prop} (H:Consistent D Extra)
    {s:State n} (hs:s∉D.core) {c:Fin 4} (h:OrbitWant Extra s c) : color D Extra s=c := by
  classical
  unfold color
  rw [if_neg hs,dif_pos (show ∃ c,OrbitWant Extra s c from ⟨c,h⟩)]
  exact H s hs _ c (Exists.choose_spec _) h

theorem color_core {n:Nat} (D:CoreSpec n) (Extra:State n→Fin 4→Prop) (s:State n) (hs:s∈D.core) :
    color D Extra s=D.d s := by
  classical
  simp only [color,if_pos hs]

theorem color_stable {n:Nat} {D:CoreSpec n} {Extra:State n→Fin 4→Prop} (H:Consistent D Extra) :
    ∀ s∉D.core,color D Extra (F n s)=color D Extra s := by
  classical
  intro s hs
  have hF:(F n s)∉D.core:=fun J=>hs ((D.stable s).1 J)
  have J:(F n).SameCycle s (F n s):=SameCycle.rfl.apply_right
  by_cases h:∃ c,OrbitWant Extra s c
  · obtain ⟨c,hc⟩:=h
    rw [color_spec H hs hc,color_spec H hF ((orbitWant_same J c).1 hc)]
  · have G:¬∃ c,OrbitWant Extra (F n s) c:=by rintro ⟨c,hc⟩;exact h ⟨c,(orbitWant_same J c).2 hc⟩
    simp only [color,if_neg hs,if_neg hF,dif_neg h,dif_neg G]

theorem color_safe {n:Nat} {D:CoreSpec n} {Extra:State n→Fin 4→Prop} (H:Consistent D Extra) :
    ∀ s,Safe s (color D Extra s) := by
  intro s
  by_cases hs:s∈D.core
  · rw [color_core D Extra s hs]
    exact D.safe s hs
  · by_cases hF:Free s
    · exact hF s SameCycle.rfl _
    · obtain ⟨t,hst,hb⟩:=nonfree_binary hs hF
      have hc:OrbitWant Extra s 3:=⟨t,hst,Or.inl ⟨hb,rfl⟩⟩
      rw [color_spec H hs hc]
      exact noncore_safe3 hs

-- Consistency reduces to only the extra prescriptions: the binary and
-- marker laws are automatically consistent off the core.
theorem consistency {n:Nat} (hn:3≤n) (D:CoreSpec n) (Extra:State n→Fin 4→Prop)
    (extra_binary:∀ s∉D.core,∀ c,Extra s c→∀ t,(F n).SameCycle s t→BinaryRep t→c=3)
    (extra_marker:∀ s∉D.core,∀ c,Extra s c→∀ t j,(F n).SameCycle s t→Mark t j→c=markColor t j)
    (extra_extra:∀ s∉D.core,∀ c,Extra s c→∀ t d,(F n).SameCycle s t→Extra t d→c=d) :
    Consistent D Extra := by
  intro s hs a b ha hb
  obtain ⟨x,hsx,hx⟩:=ha
  obtain ⟨y,hsy,hy⟩:=hb
  have hxy:=hsx.symm.trans hsy
  have hxC:x∉D.core:=fun H=>hs ((same_mem D.stable hsx).2 H)
  have hyC:y∉D.core:=fun H=>hs ((same_mem D.stable hsy).2 H)
  rcases hx with ⟨hx,ha⟩|⟨j,hx,ha⟩|hx <;>
    rcases hy with ⟨hy,hb⟩|⟨k,hy,hb⟩|hy
  · rw [ha,hb]
  · obtain ⟨r,hr⟩:=hxy.exists_nat_pow_eq
    exact False.elim (marker_from_binary_impossible hx hy _ (Nat.mod_lt _ (by omega)) _ (hr.symm.trans (pow_form x r)))
  · rw [ha,extra_binary y hyC b hy x hxy.symm hx]
  · obtain ⟨r,hr⟩:=hxy.symm.exists_nat_pow_eq
    exact False.elim (marker_from_binary_impossible hy hx _ (Nat.mod_lt _ (by omega)) _ (hr.symm.trans (pow_form y r)))
  · rw [ha,hb,markColor_same hn hx hy hxy]
  · rw [ha,extra_marker y hyC b hy x j hxy.symm hx]
  · rw [hb,extra_binary x hxC a hx y hxy hy]
  · rw [hb,extra_marker x hxC a hx y k hxy hy]
  · exact extra_extra x hxC a hx y b hxy hy

end QuaternaryColorAssign
#print axioms QuaternaryColorAssign.color_safe
#print axioms QuaternaryColorAssign.consistency
