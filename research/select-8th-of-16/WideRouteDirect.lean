import WideStageDirect
namespace SelectionProjection.Certificate

abbrev DirectRoute:=List (ℕ×ℕ) -- (fixed stride, packed low-switch masks)

def routeLane (xs : DirectRoute) (l : ℕ) : Route :=
  xs.map fun (d,S)=>(d,laneSlice S 256 l)

def wideRouteDirect (W k : ℕ) : DirectRoute → ℕ
  | []=>W
  | (d,S)::xs=>wideStageDirect (wideRouteDirect W k xs) S k d

theorem routeWord_bound (w : ℕ) (rs : Route) (hw:w<2^256)
    (hv:∀ p∈rs,stageValid p.2 p.1) : routeWord w rs<2^256 := by
  induction rs with
  | nil=>exact hw
  | cons p rs ih =>
    exact benesStage_bound (ih (fun p hp=>hv p (List.mem_cons_of_mem _ hp))) (hv p List.mem_cons_self)

theorem wideRouteDirect_lane {W w k l : ℕ} {xs : DirectRoute}
    (hl:l<2^k) (hb:w<2^256) (hw:LaneEq W w l)
    (hv:∀ p∈routeLane xs l,stageValid p.2 p.1) :
    LaneEq (wideRouteDirect W k xs) (routeWord w (routeLane xs l)) l := by
  induction xs with
  | nil=>exact hw
  | cons p xs ih =>
    rcases p with ⟨d,S⟩
    have hhead : stageValid (laneSlice S 256 l) d :=
      hv _ List.mem_cons_self
    have htail : ∀ p∈routeLane xs l,stageValid p.2 p.1 :=
      fun p hp=>hv p (List.mem_cons_of_mem _ hp)
    exact wideStageDirect_lane hl (routeWord_bound w _ hb htail) hhead
      (ih htail) (laneEq_slice S l)

def wideDirectInclusionCheck (WP WQ WS k : ℕ) (xs : DirectRoute) : Bool :=
  let A:=WP &&& wideRect WS WS k
  decide (A &&& wideRouteDirect WQ k xs=A)

/-- All relation inclusions in a batch are checked with one wide matrix
network. Each lane still verifies its switch masks and exact map into
the referenced claim, but never recomputes the renamed matrix. -/
theorem wideDirectRefCheck {WP WQ WS k l n m : ℕ} {embed : Array ℕ} {xs : DirectRoute}
    (hl:l<2^k)
    (hv:(routeLane xs l).all (fun p=>decide (stageValid p.2 p.1))=true)
    (hg:wideDirectInclusionCheck WP WQ WS k xs=true)
    (hm : allNat m (fun i=>(laneSlice WS 256 l).testBit (embed[i]!%n) &&
      decide (routeMap (routeLane xs l) (embed[i]!%n)<m))=true) :
    benesRefCheck n m (laneSlice WP 256 l) (laneSlice WQ 256 l) (laneSlice WS 256 l)
      embed (routeLane xs l)=true := by
  let P:=laneSlice WP 256 l
  let Q:=laneSlice WQ 256 l
  let S:=laneSlice WS 256 l
  let rs:=routeLane xs l
  have hv' : ∀ p∈rs,stageValid p.2 p.1 := by
    simpa [rs,List.all_eq_true,decide_eq_true_eq] using hv
  have ha : LaneEq (WP&&&wideRect WS WS k) (P&&&rectWord S S) l :=
    laneEq_and (laneEq_slice WP l) (wideRect_lane hl (laneEq_slice WS l) (laneEq_slice WS l))
  have hq : LaneEq (wideRouteDirect WQ k xs) (routeWord Q rs) l :=
    wideRouteDirect_lane hl (laneSlice_bound WQ 256 l) (laneEq_slice WQ l) hv'
  have hg' := of_decide_eq_true hg
  have hinc : (P&&&rectWord S S) &&& routeWord Q rs=P&&&rectWord S S := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi:i<256
    · have hh:=congrArg (fun x:ℕ=>x.testBit (256*l+i)) hg'
      simpa only [Nat.testBit_and,ha i hi,hq i hi] using hh
    · have h0 : (P&&&rectWord S S).testBit i=false :=
        Nat.testBit_lt_two_pow ((Nat.and_lt_two_pow _ (rectWord_bound S S)).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [Nat.testBit_and,h0]
  simp only [benesRefCheck,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hv,hm⟩,hinc⟩

#print axioms wideRouteDirect_lane
#print axioms wideDirectRefCheck
end SelectionProjection.Certificate
