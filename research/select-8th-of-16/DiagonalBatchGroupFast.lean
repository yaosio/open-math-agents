import DiagonalRouteFast
import BlockGuardedCut
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral

def diagonalBatchCheck (B : WideBatch) : Bool :=
  diagonalRouteCheck B &&
  decide (B.coverage&&&
    ((B.renamed&&&wideRect B.WS B.WS B.logSize)|||B.WE)=B.coverage)

theorem diagonalCoverage_sound {B : WideBatch} {l : ℕ}
    (hl:l<2^B.logSize) (h:diagonalBatchCheck B=true)
    (i j:Fin 16) (hne:i≠j)
    (hbit:(laneSlice B.coverage 256 l).testBit (16*i.val+j.val)=true) :
    (wordGroupMask (routeWord (laneSlice B.WQ 256 l) (routeLane B.routes l))
      (transposeWord16 (routeWord (laneSlice B.WQ 256 l) (routeLane B.routes l)))
      (laneSlice B.WS 256 l) (laneSlice B.WE 256 l)).testBit (16*i.val+j.val)=true := by
  simp only [diagonalBatchCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hr,hc⟩:=h
  simp only [diagonalRouteCheck,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨⟨hv,_⟩,hR⟩,_⟩:=hr
  let Q:=laneSlice B.WQ 256 l
  let T:=laneSlice B.WT 256 l
  let S:=laneSlice B.WS 256 l
  let E:=laneSlice B.WE 256 l
  let rs:=routeLane B.routes l
  let W:=routeWord (Q|||diagWord T) rs
  have hrs:=wideValidRoute_lane hl hv
  have hInput:LaneEq (B.WQ|||wideDiag B.WT B.logSize) (Q|||diagWord T) l :=
    laneEq_or (laneEq_slice B.WQ l) (wideDiag_lane hl)
  have hb:Q|||diagWord T<2^256 :=
    Nat.or_lt_two_pow (laneSlice_bound B.WQ 256 l) (Nat.and_lt_two_pow _ (by decide : diagConst<2^256))
  have hword:LaneEq B.renamed W l := by
    rw [hR]
    exact wideRouteDirect_lane hl hb hInput hrs
  have hcoverage : LaneEq ((B.renamed&&&wideRect B.WS B.WS B.logSize)|||B.WE)
      ((W&&&rectWord S S)|||E) l :=
    laneEq_or (laneEq_and hword (wideRect_lane hl (laneEq_slice B.WS l) (laneEq_slice B.WS l)))
      (laneEq_slice B.WE l)
  have hpos:16*i.val+j.val<256:=by have:=i.isLt;have:=j.isLt;omega
  have hbit':B.coverage.testBit (256*l+(16*i.val+j.val))=true := by
    rw [laneSlice_bit] at hbit
    simpa [hpos] using hbit
  have hh:=(and_eq_left_iff_bits _ _).mp hc _ hbit'
  rw [hcoverage _ hpos] at hh
  simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at hh
  rcases hh with ⟨hw,hs⟩|he
  · have hx:=routeWord_bit (Q|||diagWord T) rs hrs i j
    change W.testBit (16*i.val+j.val)=_ at hx
    rw [hw] at hx
    let a:Fin 16:=⟨routeMap rs i.val,routeMap_bound rs hrs i⟩
    let d:Fin 16:=⟨routeMap rs j.val,routeMap_bound rs hrs j⟩
    have hne':a≠d:=fun h=>hne (routeMap_inj rs hrs i j (congrArg Fin.val h))
    have hq:(Q|||diagWord T).testBit (16*a.val+d.val)=true:=hx.symm
    simp only [Nat.testBit_or,diagWord_bit,hne',decide_false,Bool.and_false,Bool.or_false] at hq
    have hh':=routeWord_bit Q rs hrs i j
    change (routeWord Q rs).testBit (16*i.val+j.val)=Q.testBit (16*a.val+d.val) at hh'
    rw [hq] at hh'
    simp [wordGroupMask,Nat.testBit_or,Nat.testBit_and,hh',hs,Q,S,E,rs]
  · simp [wordGroupMask,Nat.testBit_or,Nat.testBit_and,he,E]

theorem diagonalBatchGroup_sound_blocks {B : WideBatch} {q : WordClaim}
    {n P k b l : ℕ} {G : WordCut} {rev : Bool}
    (hB:diagonalBatchCheck B=true)
    (hn:0<n) (h16:n≤16) (hC : BlockProjectionValid (wordMatrix n P) (G.cut.unpack hn) k b G.charge ∧
      (∀ i:Fin n,G.kept.testBit i.val=true → ∃ j,(G.cut.unpack hn).keep i=some j) ∧
      (∀ j:Fin G.cut.m,G.kept.testBit ((G.cut.unpack hn).embed j).val=true) ∧
      ∀ i j:Fin n,G.extra.testBit (16*i.val+j.val)=true →
        (G.cut.unpack hn).extraGuardB (wordMatrix n P) i j=true)
    (hm:0<G.cut.m) (hm16:G.cut.m≤16)
    (hl:l<2^B.logSize) (hqN:q.n=G.cut.m) (hq:q.Sound)
    (hj:k-(maskSet n G.cut.d).card<G.cut.m)
    (hk:q.k=(if rev then G.cut.m-1-(k-(maskSet n G.cut.d).card) else k-(maskSet n G.cut.d).card))
    (hb:b-G.charge-1≤q.b)
    (hp:laneSlice B.WP 256 l=P) (hqword:laneSlice B.WQ 256 l=q.oriented rev)
    (hs:laneSlice B.WS 256 l=G.kept) (ht:laneSlice B.WT 256 l=2^G.cut.m-1)
    (he:laneSlice B.WE 256 l=G.extra) {i j:Fin n} (hne:i≠j)
    (hc:(laneSlice B.coverage 256 l).testBit (16*i.val+j.val)=true):
    ∀ a t:Tree n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix n P)) k b := by
  obtain ⟨hcut,hkeep,hE,hx⟩:=hC
  have hmap:allNat G.cut.m (fun i=>(laneSlice B.WS 256 l).testBit (G.cut.embed[i]!%n))=true := by
    rw [hs]
    apply allNat_iff.mpr
    exact hE
  have hRoute:diagonalRouteCheck B=true:=by
    simp only [diagonalBatchCheck,Bool.and_eq_true] at hB
    exact hB.1
  have href:=diagonalRoute_refCheck hl h16 hn hRoute ht hmap
  rw [hp,hqword,hs] at href
  let i' : Fin 16:=⟨i.val,i.isLt.trans_le h16⟩
  let j' : Fin 16:=⟨j.val,j.isLt.trans_le h16⟩
  have hne':i'≠j':=fun hh=>hne (Fin.ext (congrArg (fun x : Fin 16=>x.val) hh))
  have hcov:=diagonalCoverage_sound hl hB i' j' hne' hc
  rw [hqword,hs,he] at hcov
  exact wordClaim_groupMask_sound_blocks hn h16 hm hqN hm16 hq hcut hj hk hb href hkeep hx hne hcov

#print axioms diagonalBatchGroup_sound_blocks
end SelectionProjection.Certificate.WideGeneral
