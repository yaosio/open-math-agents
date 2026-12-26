import IndexedCycle

namespace RainbowOrder
open IsoCore BuildAlternating LatinProlong CycleSplice

abbrev V (m:Nat) := Option (Sum (Fin m) (Fin m))
def Akey {m:Nat} (a:Fin m) : V m := some (.inl a)
def Bkey {m:Nat} (a:Fin m) : V m := some (.inr a)

def rankNat (m:Nat) : V m→Nat
  | none => 0
  | some (.inl a) => if a.val=0 then 2*m-1 else if a.val=1 then 2*m else 2*a.val-1
  | some (.inr a) => if a.val=0 then 1 else 2*a.val

theorem rank_bound (m:Nat) (hm:2<m) (a:V m) : rankNat m a<2*m+1 := by
  cases a with
  | none => simp [rankNat]
  | some a =>
    cases a with
    | inl a =>
      have H:=a.isLt
      simp only [rankNat]
      split
      · omega
      · split <;> omega
    | inr a =>
      have H:=a.isLt
      simp only [rankNat]
      split <;> omega

theorem rank_inj (m:Nat) (hm:2<m) : Function.Injective (rankNat m) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b =>
      cases b with
      | inl b =>
        have Hb:=b.isLt
        simp only [rankNat] at h
        split at h
        · omega
        · split at h <;> omega
      | inr b =>
        have Hb:=b.isLt
        simp only [rankNat] at h
        split at h <;> omega
  | some a =>
    cases b with
    | none =>
      cases a with
      | inl a =>
        have Ha:=a.isLt
        simp only [rankNat] at h
        split at h
        · omega
        · split at h <;> omega
      | inr a =>
        have Ha:=a.isLt
        simp only [rankNat] at h
        split at h <;> omega
    | some b =>
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          have Ha:=a.isLt
          have Hb:=b.isLt
          congr
          apply Fin.ext
          simp only [rankNat] at h
          split at h <;> split at h <;> try split at h <;> try split at h
          all_goals omega
        | inr b =>
          have Ha:=a.isLt
          have Hb:=b.isLt
          simp only [rankNat] at h
          split at h <;> split at h <;> try split at h
          all_goals omega
      | inr a =>
        cases b with
        | inl b =>
          have Ha:=a.isLt
          have Hb:=b.isLt
          simp only [rankNat] at h
          split at h <;> split at h <;> try split at h
          all_goals omega
        | inr b =>
          have Ha:=a.isLt
          have Hb:=b.isLt
          congr
          apply Fin.ext
          simp only [rankNat] at h
          split at h <;> split at h <;> omega

def rank (m:Nat) (hm:2<m) (a:V m) : Fin (2*m+1) := ⟨rankNat m a,rank_bound m hm a⟩

theorem rank_bij (m:Nat) (hm:2<m) : Bij (rank m hm) := by
  refine ⟨fun a b h=>rank_inj m hm (congrArg Fin.val h),?_⟩
  intro i
  have hi:=i.isLt
  by_cases h0:i.val=0
  · exact ⟨none,Fin.ext h0.symm⟩
  · by_cases h1:i.val=1
    · refine ⟨Bkey (⟨0,by omega⟩:Fin m),Fin.ext ?_⟩
      simp [rank,rankNat,Bkey,h1]
    · by_cases ha:i.val=2*m-1
      · refine ⟨Akey (⟨0,by omega⟩:Fin m),Fin.ext ?_⟩
        simp [rank,rankNat,Akey,ha]
      · by_cases hb:i.val=2*m
        · refine ⟨Akey (⟨1,by omega⟩:Fin m),Fin.ext ?_⟩
          simp [rank,rankNat,Akey,hb]
        · by_cases he:i.val%2=0
          · let a:Fin m:=⟨i.val/2,by omega⟩
            refine ⟨Bkey a,Fin.ext ?_⟩
            have hn:a.val≠0:=by simp [a]; omega
            simp [rank,rankNat,Bkey,hn,a]
            omega
          · let a:Fin m:=⟨(i.val+1)/2,by omega⟩
            refine ⟨Akey a,Fin.ext ?_⟩
            have hn:a.val≠0:=by simp [a]; omega
            have hn1:a.val≠1:=by simp [a]; omega
            simp [rank,rankNat,Akey,hn,hn1,a]
            omega

noncomputable def enum (m:Nat) (hm:2<m) : Iso (Fin (2*m+1)) (V m) :=
  symm (ofBij (rank m hm) (rank_bij m hm))

noncomputable def order (m:Nat) (hm:2<m) : CyclicOrder (V m) :=
  IndexedCycle.indexed (2*m+1) (by omega) (enum m hm)

theorem rank_next (m:Nat) (hm:2<m) (x:V m) :
    rankNat m ((order m hm).next x)=(rankNat m x+1)%(2*m+1) := by
  let e:=enum m hm
  have H:=IndexedCycle.next_index (2*m+1) (by omega) e (e.inv x)
  rw [e.right] at H
  have E : rank m hm ((order m hm).next x) = CyclicOrder.next (by omega : 1<2*m+1) (rank m hm x) := by
    change e.inv ((order m hm).next x)=_
    change (order m hm).next x=e.to (CyclicOrder.next (by omega : 1<2*m+1) (e.inv x)) at H
    rw [H,e.left]
    rfl
  exact congrArg Fin.val E

theorem rank_prev (m:Nat) (hm:2<m) (x:V m) :
    rankNat m ((order m hm).prev x)=(2*m+1-1+rankNat m x)%(2*m+1) := by
  let e:=enum m hm
  have H:=IndexedCycle.prev_index (2*m+1) (by omega) e (e.inv x)
  rw [e.right] at H
  have E : rank m hm ((order m hm).prev x) = CyclicOrder.prev (by omega : 1<2*m+1) (rank m hm x) := by
    change e.inv ((order m hm).prev x)=_
    change (order m hm).prev x=e.to (CyclicOrder.prev (by omega : 1<2*m+1) (e.inv x)) at H
    rw [H,e.left]
    rfl
  exact congrArg Fin.val E

theorem rainbow_iff (m:Nat) (hm:2<m) (x y:V m) :
    (x,y)∈chain ((order m hm).row none) ↔ rankNat m x<2*m ∧ rankNat m y=rankNat m x+1 := by
  rw [(order m hm).arcs]
  have H:rankNat m ((order m hm).prev none)=2*m := by
    rw [rank_prev];simp [rankNat,Nat.mod_eq_of_lt (by omega : 2*m<2*m+1)]
  have B:=rank_bound m hm x
  constructor
  · intro ⟨h1,h2⟩
    have Hx:rankNat m x≠2*m:=fun he=>h1 (rank_inj m hm (he.trans H.symm))
    have hlt:rankNat m x<2*m:=by omega
    refine ⟨hlt,?_⟩
    rw [h2,rank_next,Nat.mod_eq_of_lt (by omega :rankNat m x+1<2*m+1)]
  · intro ⟨h1,h2⟩
    refine ⟨?_,?_⟩
    · intro he
      rw [he,H] at h1
      omega
    · apply rank_inj m hm
      rw [rank_next,Nat.mod_eq_of_lt (by omega :rankNat m x+1<2*m+1)]
      exact h2


theorem aa_arc (m:Nat) (hm:2<m) (a b:Fin m) :
    (Akey a,Akey b)∈chain ((order m hm).row none) ↔ a.val=0 ∧ b.val=1 := by
  rw [rainbow_iff]
  have ha:=a.isLt; have hb:=b.isLt
  unfold Akey
  simp only [rankNat]
  by_cases A0:a.val=0 <;> by_cases A1:a.val=1 <;> by_cases B0:b.val=0 <;> by_cases B1:b.val=1 <;>
    simp [A0,A1,B0,B1] <;> omega

theorem bb_arc (m:Nat) (hm:2<m) (a b:Fin m) :
    (Bkey a,Bkey b)∈chain ((order m hm).row none) ↔ a.val=0 ∧ b.val=1 := by
  rw [rainbow_iff]
  have ha:=a.isLt; have hb:=b.isLt
  unfold Bkey
  simp only [rankNat]
  by_cases A0:a.val=0 <;> by_cases B0:b.val=0 <;> simp [A0,B0] <;> omega

theorem ab_arc (m:Nat) (hm:2<m) (a b:Fin m) :
    (Akey a,Bkey b)∈chain ((order m hm).row none) ↔ 1<a.val ∧ a=b := by
  rw [rainbow_iff]
  have ha:=a.isLt; have hb:=b.isLt
  have E:a=b ↔ a.val=b.val:=⟨fun h=>congrArg Fin.val h,fun h=>Fin.ext h⟩
  rw [E]
  unfold Akey Bkey
  simp only [rankNat]
  by_cases A0:a.val=0 <;> by_cases A1:a.val=1 <;> by_cases B0:b.val=0 <;>
    simp [A0,A1,B0] <;> omega

theorem ba_arc (m:Nat) (hm:2<m) (a b:Fin m) :
    (Bkey a,Akey b)∈chain ((order m hm).row none) ↔ a.val≠0 ∧ b=CyclicOrder.next (by omega : 1<m) a := by
  rw [rainbow_iff]
  have ha:=a.isLt; have hb:=b.isLt
  have E:b=CyclicOrder.next (by omega : 1<m) a ↔ b.val=(a.val+1)%m:=⟨fun h=>congrArg Fin.val h,fun h=>Fin.ext h⟩
  rw [E]
  unfold Akey Bkey
  simp only [rankNat]
  by_cases h:a.val+1<m
  · rw [Nat.mod_eq_of_lt h]
    by_cases A0:a.val=0 <;> by_cases B0:b.val=0 <;> by_cases B1:b.val=1 <;>
      simp [A0,B0,B1] <;> omega
  · have H:a.val+1=m:=by omega
    rw [H,Nat.mod_self]
    by_cases A0:a.val=0 <;> by_cases B0:b.val=0 <;> by_cases B1:b.val=1 <;>
      simp [A0,B0,B1] <;> omega

theorem none_arc (m:Nat) (hm:2<m) (b:V m) :
    (none,b)∈chain ((order m hm).row none) ↔ b=Bkey (CyclicOrder.zero m (by omega)) := by
  rw [rainbow_iff]
  cases b with
  | none => simp [rankNat,Bkey]
  | some b =>
    cases b with
    | inl b =>
      have hb:=b.isLt
      simp only [rankNat,Bkey]
      by_cases h:b.val=0 <;> by_cases h1:b.val=1 <;> simp [h,h1] <;> omega
    | inr b =>
      have hb:=b.isLt
      simp only [rankNat,Bkey,Option.some.injEq,Sum.inr.injEq]
      have E:b=CyclicOrder.zero m (by omega) ↔ b.val=0:=⟨fun h=>congrArg Fin.val h,fun h=>Fin.ext h⟩
      rw [E]
      by_cases h:b.val=0 <;> simp [h] <;> omega

theorem no_to_none (m:Nat) (hm:2<m) (a:V m) :
    (a,none)∉chain ((order m hm).row none) := by
  rw [rainbow_iff]
  simp [rankNat]

end RainbowOrder

#print axioms RainbowOrder.rank_bij
#print axioms RainbowOrder.rainbow_iff
#print axioms RainbowOrder.ba_arc
#print axioms RainbowOrder.none_arc
