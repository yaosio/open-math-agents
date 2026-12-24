import WideRouteDirect
import BenesSet
namespace SelectionProjection.Certificate

theorem laneEq_eq_slice {W w l : ℕ} (hw:w<2^256) (he:LaneEq W w l) :
    laneSlice W 256 l=w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [laneSlice_bit]
  by_cases hi:i<256
  · simp [hi,he i hi]
  · have hz:w.testBit i=false :=
      Nat.testBit_lt_two_pow (hw.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi,hz,Bool.and_false]

def wideStageValid (k : ℕ) (p : ℕ×ℕ) : Bool :=
  let d:=p.1
  let S:=p.2
  let V:=repeatWord 65535 256 k
  let H:=wideShiftLeft S 256 k d
  decide (0<d ∧ d<16 ∧ S&&&V=S ∧ H&&&V=H ∧ S&&&H=0)

theorem wideStageValid_lane {k l : ℕ} {p : ℕ×ℕ}
    (hl:l<2^k) (h:wideStageValid k p=true) :
    stageValid (laneSlice p.2 256 l) p.1 := by
  rcases p with ⟨d,S⟩
  simp only [wideStageValid,decide_eq_true_eq] at h
  obtain ⟨hd,hd16,hs,hh,hdis⟩:=h
  let s:=laneSlice S 256 l
  have h1:=lane_and_inclusion (width:=256) (l:=l) hs
  rw [repeatWord_slice (by decide) hl] at h1
  have hb : s<2^16 := by
    change laneSlice S 256 l<2^16
    rw [←h1]
    exact Nat.and_lt_two_pow _ (show 65535 < (2:ℕ)^16 by decide)
  have hb' : s<<<d<2^256 := by
    rw [Nat.shiftLeft_eq]
    have hpow:2^d≤(2:ℕ)^16:=Nat.pow_le_pow_right (by decide) (by omega)
    have hle : s*2^d<2^16*2^16 := Nat.mul_lt_mul_of_lt_of_le hb hpow (by decide)
    exact hle.trans (by decide)
  have hshift:laneSlice (wideShiftLeft S 256 k d) 256 l=s<<<d :=
    laneEq_eq_slice hb' (laneEq_shiftLeft hl (laneEq_slice S l))
  have h2:=lane_and_inclusion (width:=256) (l:=l) hh
  rw [hshift,repeatWord_slice (by decide) hl] at h2
  have hbound : s<<<d<65536 := by
    rw [←h2]
    exact Nat.and_lt_two_pow _ (show 65535 < (2:ℕ)^16 by decide)
  have h3:=congrArg (fun w=>laneSlice w 256 l) hdis
  rw [laneSlice_and,hshift] at h3
  have hzero:laneSlice 0 256 l=0:=by simp [laneSlice]
  rw [hzero] at h3
  exact ⟨hd,hd16,h3,hbound⟩

theorem wideValidRoute_lane {k l : ℕ} {xs : DirectRoute}
    (hl:l<2^k) (h:xs.all (wideStageValid k)=true) :
    ∀ p∈routeLane xs l,stageValid p.2 p.1 := by
  simp only [List.all_eq_true] at h
  intro p hp
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
  exact wideStageValid_lane hl (h q hq)

def wideRouteSet (W k : ℕ) : DirectRoute  →  ℕ
  | []=>W
  | (d,S)::xs=>wideRouteSet (wideSwap W S k d) k xs

theorem wideRouteSet_lane {k l W w : ℕ} {xs : DirectRoute}
    (hl:l<2^k) (h:∀ p∈routeLane xs l,stageValid p.2 p.1)
    (hb:w<2^256) (hw:LaneEq W w l) :
    LaneEq (wideRouteSet W k xs) (routeSet w (routeLane xs l)) l := by
  induction xs generalizing W w with
  | nil=>exact hw
  | cons p xs ih =>
    rcases p with ⟨d,S⟩
    have hhead:stageValid (laneSlice S 256 l) d:=h _ List.mem_cons_self
    have htail:∀ p∈routeLane xs l,stageValid p.2 p.1 :=
      fun p hp=>h p (List.mem_cons_of_mem _ hp)
    have hb' : laneSlice S 256 l<<<d<2^256 := hhead.2.2.2.trans (by decide)
    exact ih htail (swapMasked_bound hb hb') (wideSwap_lane hl hb hw (laneEq_slice S l))

theorem wideRouteSet_bound (w : ℕ) (rs : Route) (hb:w<2^256)
    (h:∀ p∈rs,stageValid p.2 p.1) : routeSet w rs<2^256 := by
  induction rs generalizing w with
  | nil=>exact hb
  | cons p rs ih =>
    have hs:=h p List.mem_cons_self
    have hb':p.2<<<p.1<2^256 := hs.2.2.2.trans (by decide)
    exact ih _ (swapMasked_bound hb hb') (fun r hr=>h r (List.mem_cons_of_mem _ hr))

def wideSetRangeCheck (WS WT k : ℕ) (xs : DirectRoute) : Bool :=
  let S:=wideRouteSet WS k xs
  decide (S&&&WT=S)

theorem wideSetRange_lane {WS WT k l m : ℕ} {xs : DirectRoute}
    (hl:l<2^k) (hv:xs.all (wideStageValid k)=true)
    (h:wideSetRangeCheck WS WT k xs=true)
    (ht:laneSlice WT 256 l=2^m-1) :
    routeSet (laneSlice WS 256 l) (routeLane xs l) &&& (2^m-1)=
      routeSet (laneSlice WS 256 l) (routeLane xs l) := by
  have hvalid := wideValidRoute_lane hl hv
  have hb:=wideRouteSet_bound _ _ (laneSlice_bound WS 256 l) hvalid
  have he:=laneEq_eq_slice hb (wideRouteSet_lane hl hvalid (laneSlice_bound WS 256 l) (laneEq_slice WS l))
  have hg:wideRouteSet WS k xs&&&WT=wideRouteSet WS k xs:=of_decide_eq_true h
  have hh:=lane_and_inclusion (width:=256) (l:=l) hg
  simpa [he,ht] using hh

/-- The wide stage/range/inclusion tests replace per-lane permutation and
matrix loops. Only the exact retained-set map and claim data are needed
in the local projection proof. -/
theorem wideSetRefCheck {WP WQ WS WT k l n m : ℕ} {embed : Array ℕ} {xs : DirectRoute}
    (hl:l<2^k) (hn:n≤16)
    (hv:xs.all (wideStageValid k)=true)
    (hr:wideSetRangeCheck WS WT k xs=true)
    (ht:laneSlice WT 256 l=2^m-1)
    (hg:wideDirectInclusionCheck WP WQ WS k xs=true)
    (he:allNat m (fun i=> (laneSlice WS 256 l).testBit (embed[i]!%n))=true)
    (hn0:0<n) :
    benesRefCheck n m (laneSlice WP 256 l) (laneSlice WQ 256 l) (laneSlice WS 256 l)
      embed (routeLane xs l)=true := by
  have hs:=wideValidRoute_lane hl hv
  apply wideDirectRefCheck hl (List.all_eq_true.mpr (fun p hp=>decide_eq_true (hs p hp))) hg
  simp only [allNat_iff, Bool.and_eq_true,decide_eq_true_eq] at he ⊢
  intro i
  let j : Fin 16 := ⟨embed[i.val]!%n,(Nat.mod_lt _ hn0).trans_le hn⟩
  exact ⟨he i,routeSet_range hs (wideSetRange_lane hl hv hr ht) j (he i)⟩

#print axioms wideStageValid_lane
#print axioms wideSetRefCheck
end SelectionProjection.Certificate
