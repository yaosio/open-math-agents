import WideBatchGroup
import FastRect
import DiagSpread
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral

def diagConst : ℕ := 0x8000400020001000080004000200010000800040002000100008000400020001

theorem diagConst_bit : ∀ i j : Fin 16,
    diagConst.testBit (16*i.val+j.val)=decide (i=j) := by decide +kernel

def diagWord (S : ℕ) : ℕ := fastRect S S &&& diagConst

theorem diagWord_bit (S : ℕ) (i j : Fin 16) :
    (diagWord S).testBit (16*i.val+j.val)=(S.testBit i.val && decide (i=j)) := by
  simp only [diagWord,Nat.testBit_and,fastRect_eq,rectWord_bit,diagConst_bit]
  by_cases h:i=j
  · subst j; simp
  · simp [h]

def wideDiag (W k : ℕ) : ℕ := wideDiagSpread W k

theorem wideDiag_lane {W k l : ℕ} (hl:l<2^k) :
    LaneEq (wideDiag W k) (diagWord (laneSlice W 256 l)) l := by
  intro t ht
  have h:=wideDiagSpread_lane hl (laneEq_slice W l)
  change (wideDiagSpread W k).testBit (256*l+t)=(diagWord (laneSlice W 256 l)).testBit t
  rw [h t ht]
  let i:Fin 16:=⟨t/16,by omega⟩
  let j:Fin 16:=⟨t%16,by omega⟩
  have he:16*i.val+j.val=t:=by dsimp [i,j];omega
  rw [←he,diagSpread16_bit,diagWord_bit]

def diagonalRouteCheck (B : WideBatch) : Bool :=
  B.routes.all (wideStageValid B.logSize) &&
  (let D:=repeatWord diagConst 256 B.logSize
   decide (B.WP&&&D=0 ∧ B.WQ&&&D=0)) &&
  decide (B.renamed=wideRouteDirect (B.WQ|||wideDiag B.WT B.logSize) B.logSize B.routes) &&
  (let A:=(B.WP&&&wideRect B.WS B.WS B.logSize)|||wideDiag B.WS B.logSize
   decide (A&&&B.renamed=A))

theorem diagonalRoute_refCheck {B : WideBatch} {l n m : ℕ} {embed : Array ℕ}
    (hl:l<2^B.logSize) (h16:n≤16) (hn:0<n)
    (h:diagonalRouteCheck B=true)
    (ht:laneSlice B.WT 256 l=2^m-1)
    (he:allNat m (fun i=>(laneSlice B.WS 256 l).testBit (embed[i]!%n))=true) :
    benesRefCheck n m (laneSlice B.WP 256 l) (laneSlice B.WQ 256 l)
      (laneSlice B.WS 256 l) embed (routeLane B.routes l)=true := by
  simp only [diagonalRouteCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hv,⟨hdP,hdQ⟩⟩,hR⟩,hA⟩:=h
  let P:=laneSlice B.WP 256 l
  let Q:=laneSlice B.WQ 256 l
  let S:=laneSlice B.WS 256 l
  let T:=laneSlice B.WT 256 l
  let rs:=routeLane B.routes l
  have hrs:∀ p∈rs,stageValid p.2 p.1:=wideValidRoute_lane hl hv
  have hQd (i:Fin 16) : Q.testBit (16*i.val+i.val)=false := by
    have hh:=congrArg (fun x:ℕ=>x.testBit (256*l+(16*i.val+i.val))) hdQ
    have hpos:16*i.val+i.val<256:=by have:=i.isLt;omega
    simp only [Nat.testBit_and,(laneEq_slice B.WQ l _ hpos),
      (laneEq_const (by decide : diagConst<2^256) hl _ hpos),diagConst_bit,
      decide_true,Bool.and_true,Nat.zero_testBit] at hh
    exact hh
  have hPd (i:Fin 16) : P.testBit (16*i.val+i.val)=false := by
    have hh:=congrArg (fun x:ℕ=>x.testBit (256*l+(16*i.val+i.val))) hdP
    have hpos:16*i.val+i.val<256:=by have:=i.isLt;omega
    simp only [Nat.testBit_and,(laneEq_slice B.WP l _ hpos),
      (laneEq_const (by decide : diagConst<2^256) hl _ hpos),diagConst_bit,
      decide_true,Bool.and_true,Nat.zero_testBit] at hh
    exact hh
  have hInput : LaneEq (B.WQ|||wideDiag B.WT B.logSize) (Q|||diagWord T) l :=
    laneEq_or (laneEq_slice B.WQ l) (wideDiag_lane hl)
  have hbound:Q|||diagWord T<2^256 := by
    apply Nat.or_lt_two_pow (laneSlice_bound B.WQ 256 l)
    exact Nat.and_lt_two_pow _ (by decide : diagConst<2^256)
  have hword:LaneEq B.renamed (routeWord (Q|||diagWord T) rs) l := by
    rw [hR]
    exact wideRouteDirect_lane hl hbound hInput hrs
  have hmask:LaneEq ((B.WP&&&wideRect B.WS B.WS B.logSize)|||wideDiag B.WS B.logSize)
      ((P&&&rectWord S S)|||diagWord S) l :=
    laneEq_or (laneEq_and (laneEq_slice B.WP l) (wideRect_lane hl (laneEq_slice B.WS l) (laneEq_slice B.WS l))) (wideDiag_lane hl)
  have hincl (i j:Fin 16) (hh:((P&&&rectWord S S)|||diagWord S).testBit (16*i.val+j.val)=true) :
      (Q|||diagWord T).testBit (16*routeMap rs i.val+routeMap rs j.val)=true := by
    have hpos:16*i.val+j.val<256:=by have:=i.isLt;have:=j.isLt;omega
    have hx:=congrArg (fun x:ℕ=>x.testBit (256*l+(16*i.val+j.val))) hA
    simp only [Nat.testBit_and,hmask _ hpos,hword _ hpos,hh,Bool.true_and] at hx
    have hbit:=routeWord_bit (Q|||diagWord T) rs hrs i j
    exact hbit ▸ hx
  have hmap (i:Fin 16) (hi:S.testBit i.val=true) : routeMap rs i.val<m := by
    have hd:((P&&&rectWord S S)|||diagWord S).testBit (16*i.val+i.val)=true := by
      simp [Nat.testBit_or,diagWord_bit,hi]
    have hh:=hincl i i hd
    let j:Fin 16:=⟨routeMap rs i.val,routeMap_bound rs hrs i⟩
    change (Q|||diagWord T).testBit (16*j.val+j.val)=true at hh
    simp only [Nat.testBit_or,hQd j,diagWord_bit,decide_true,Bool.and_true,Bool.false_or] at hh
    change (laneSlice B.WT 256 l).testBit j.val=true at hh
    rw [ht,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hh
    exact hh
  have hinc:(P&&&rectWord S S)&&&routeWord Q rs=P&&&rectWord S S := by
    rw [and_eq_left_iff_bits]
    intro t hh
    have ht':t<256:=by
      by_contra hbad
      have hz:(P&&&rectWord S S).testBit t=false:=
        Nat.testBit_lt_two_pow ((Nat.and_lt_two_pow _ (rectWord_bound S S)).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hz] at hh
    let i:Fin 16:=⟨t/16,by omega⟩
    let j:Fin 16:=⟨t%16,by omega⟩
    have heq:16*i.val+j.val=t:=by
      dsimp [i,j]
      omega
    rw [←heq] at hh ⊢
    have hne:i≠j:=by
      intro heq
      rw [←heq] at hh
      simp only [Nat.testBit_and,hPd i,Bool.false_and,Bool.false_eq_true] at hh
    have hx:((P&&&rectWord S S)|||diagWord S).testBit (16*i.val+j.val)=true:=by
      simp [Nat.testBit_or,hh]
    have hv':=hincl i j hx
    let a:Fin 16:=⟨routeMap rs i.val,routeMap_bound rs hrs i⟩
    let d:Fin 16:=⟨routeMap rs j.val,routeMap_bound rs hrs j⟩
    have hne':a≠d:=fun he=>hne (routeMap_inj rs hrs i j (congrArg Fin.val he))
    change (Q|||diagWord T).testBit (16*a.val+d.val)=true at hv'
    simp only [Nat.testBit_or,diagWord_bit,hne',decide_false,Bool.and_false,Bool.or_false] at hv'
    have hb:=routeWord_bit Q rs hrs i j
    change (routeWord Q rs).testBit (16*i.val+j.val)=Q.testBit (16*routeMap rs i.val+routeMap rs j.val) at hb
    rw [hb]
    exact hv'
  simp only [benesRefCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,allNat_iff]
  refine ⟨⟨hrs,?_⟩,hinc⟩
  intro i
  let j:Fin 16:=⟨embed[i.val]!%n,(Nat.mod_lt _ hn).trans_le h16⟩
  have hj:=allNat_iff.mp he i
  exact ⟨hj,hmap j hj⟩

#print axioms diagonalRoute_refCheck
end SelectionProjection.Certificate.WideGeneral
