import FastCompactBlocks
import GroupedLedger
import WideBatchLedger
import WordAdjacentMedian
namespace SelectionProjection.Certificate.WideGeneral

def BlockTree.fastClaim {h:ℕ} (t:BlockTree h) (i:ℕ):WordClaim :=
  let w:=t.fastRecord i%2^144
  ⟨laneSlice (w>>>120) 5 0,laneSlice (w>>>125) 5 0,laneSlice (w>>>130) 5 0,upperDecode w⟩

theorem BlockTree.fastClaim_eq {h count i:ℕ} (t:BlockTree h)
    (hcount:count≤2^h*256) (hi:i<count):
    t.fastClaim i=(t.table count).claim i := by
  unfold fastClaim CompactClaimTable.claim
  rw [t.fastRecord_eq hcount hi,CompactClaimTable.record_raw]

def fastPriorLookup {h:ℕ} (t:BlockTree h) (i:ℕ):ClaimLookup :=
  fun j=>if j<i then
    let q:=t.fastClaim j
    if q.n≤16 then some (toPacked q) else none
  else none

theorem fastPriorLookup_sound {h count i:ℕ} {t:BlockTree h}
    (hcount:count≤2^h*256) (hi:i<count)
    (he:∀ j,j<i→((t.table count).claim j).Sound):
    LookupSound (fastPriorLookup t i) := by
  intro j q hq
  unfold fastPriorLookup at hq
  by_cases hj:j<i
  · simp only [hj,if_true] at hq
    by_cases hn:(t.fastClaim j).n≤16
    · simp only [hn,if_true,Option.some.injEq] at hq
      rw [←hq,toPacked_sound hn,t.fastClaim_eq hcount (hj.trans hi)]
      exact he j hj
    · simp [hn] at hq
  · simp [hj] at hq

inductive GlobalOtherRule where
  | direct (r:GroupedGeneral.GroupedRule)
  | adjacent (ref:ℕ)
  deriving Inhabited

def globalOtherCheck {h:ℕ} (t:BlockTree h) (count i:ℕ) (r:GlobalOtherRule):Bool :=
  let c:=t.fastClaim i
  decide (i<count ∧ c.n≤16) &&
  match r with
  | .direct r=>GroupedGeneral.lookupStep (fastPriorLookup t i) (toPacked c) r
  | .adjacent ref=>
    let q:=t.fastClaim ref
    decide (ref<i ∧ 2≤q.n ∧ 0<c.k ∧ c.k<q.n ∧ q.n=2*c.k ∧
      q.k=c.k-1 ∧ c.n=q.n+1 ∧ c.b=q.b+2 ∧ q.word=0 ∧ c.word=0)

theorem globalOtherCheck_sound {h count i:ℕ} {t:BlockTree h} {r:GlobalOtherRule}
    (hcount:count≤2^h*256)
    (he:∀ j,j<i→((t.table count).claim j).Sound)
    (hcheck:globalOtherCheck t count i r=true):
    ((t.table count).claim i).Sound := by
  simp only [globalOtherCheck,Bool.and_eq_true,decide_eq_true_eq] at hcheck
  obtain ⟨⟨hi,hn⟩,hc⟩:=hcheck
  rw [←t.fastClaim_eq hcount hi]
  cases r with
  | direct r=>
    rw [←toPacked_sound hn]
    exact GroupedGeneral.lookupStep_sound _ _ _ (fastPriorLookup_sound hcount hi he) hc
  | adjacent ref=>
    simp only [decide_eq_true_eq] at hc
    obtain ⟨href,hn0,hk,hk2,hs,hqk,hcn,hcb,hqw,hcw⟩:=hc
    have hq:=he ref href
    rw [←t.fastClaim_eq hcount (href.trans hi)] at hq
    have hq':(⟨(t.fastClaim ref).n,(t.fastClaim i).k-1,(t.fastClaim ref).b,0⟩:WordClaim).Sound:=by
      rw [←hqk,←hqw]
      exact hq
    have hh:=wordAdjacentMedian hn0 hk hk2 hs hq'
    rw [←hcn,←hcb,←hcw] at hh
    exact hh

structure GlobalOtherEntry where
  id:ℕ
  rule:GlobalOtherRule
  deriving Inhabited

def globalOtherMask : List GlobalOtherEntry→ℕ
  | []=>0
  | a::as=>(1<<<a.id)|||globalOtherMask as

theorem globalOtherMask_mem {xs:List GlobalOtherEntry} {i:ℕ}
    (h:(globalOtherMask xs).testBit i=true):∃ a∈xs,a.id=i := by
  induction xs with
  | nil=>simp [globalOtherMask] at h
  | cons a as ih=>
    simp only [globalOtherMask,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · have he:a.id=i:=by simpa [Nat.shiftLeft_eq,Nat.testBit_two_pow] using h
      exact ⟨a,List.mem_cons_self,he⟩
    · obtain ⟨b,hb,he⟩:=ih h
      exact ⟨b,List.mem_cons_of_mem _ hb,he⟩

def globalOtherBatchCheck {h:ℕ} (t:BlockTree h) (count:ℕ) (xs:List GlobalOtherEntry):Bool :=
  xs.all fun a=>globalOtherCheck t count a.id a.rule

theorem globalOtherBatch_sound {h count i:ℕ} {t:BlockTree h} {xs:List GlobalOtherEntry}
    (hcount:count≤2^h*256)
    (hb:globalOtherBatchCheck t count xs=true)
    (hi:(globalOtherMask xs).testBit i=true)
    (he:∀ j,j<i→((t.table count).claim j).Sound):
    ((t.table count).claim i).Sound := by
  obtain ⟨a,ha,rfl⟩:=globalOtherMask_mem hi
  exact globalOtherCheck_sound hcount he (List.all_eq_true.mp hb a ha)

#print axioms globalOtherBatch_sound
end SelectionProjection.Certificate.WideGeneral
