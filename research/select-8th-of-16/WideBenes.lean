import SwapLanes
import BenesRef
namespace SelectionProjection.Certificate

structure WideStage where
  d : ℕ
  row : ℕ
  col : ℕ

def wideStageCheck (s : WideStage) : Bool :=
  decide (s.row &&& (s.row<<<(16*s.d))=0 ∧ s.col &&& (s.col<<<s.d)=0)

def wideStage (w : ℕ) (s : WideStage) : ℕ :=
  swapMasked (swapMasked w s.col s.d) s.row (16*s.d)

def wideRoute (w : ℕ) : List WideStage→ℕ
  | []=>w
  | s::xs=>wideStage (wideRoute w xs) s

def wideLaneStageCheck (l : ℕ) (s : WideStage) (r : ℕ×ℕ) : Bool :=
  let d:=r.1
  let S:=r.2
  let R:=rectWord S 65535
  let C:=rectWord 65535 S
  decide (s.d=d ∧ stageValid S d ∧
    R &&& (R<<<(16*d))=0 ∧ R<<<(16*d)<2^256 ∧
    C &&& (C<<<d)=0 ∧ C<<<d<2^256 ∧
    laneSlice s.row 256 l=R ∧ laneSlice (s.row<<<(16*d)) 256 l=R<<<(16*d) ∧
    laneSlice s.col 256 l=C ∧ laneSlice (s.col<<<d) 256 l=C<<<d)

def wideLaneCheck (l : ℕ) : List WideStage→Route→Bool
  | [],[]=>true
  | s::xs,r::rs=>wideLaneStageCheck l s r && wideLaneCheck l xs rs
  | _,_=>false

theorem wideStage_lane {w l : ℕ} {s : WideStage} {r : ℕ×ℕ}
    (hg : wideStageCheck s=true) (hl : wideLaneStageCheck l s r=true) :
    laneSlice (wideStage w s) 256 l=benesStage (laneSlice w 256 l) r.2 r.1 := by
  rcases s with ⟨d,row,col⟩
  rcases r with ⟨e,S⟩
  simp only [wideStageCheck,decide_eq_true_eq] at hg
  simp only [wideLaneStageCheck,decide_eq_true_eq] at hl
  obtain ⟨he,_,hR,hRb,hC,hCb,hr,hrh,hc,hch⟩:=hl
  dsimp at he hR hRb hC hCb hr hrh hc hch hg
  subst e
  unfold wideStage benesStage
  rw [swapMasked_lane hg.1 hR hRb hr hrh,swapMasked_lane hg.2 hC hCb hc hch]

theorem wideRoute_lane {w l : ℕ} {xs : List WideStage} {rs : Route}
    (hg : xs.all wideStageCheck=true) (hl : wideLaneCheck l xs rs=true) :
    laneSlice (wideRoute w xs) 256 l=routeWord (laneSlice w 256 l) rs := by
  induction xs generalizing rs with
  | nil =>
    cases rs
    · rfl
    · contradiction
  | cons s xs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      simp only [List.all_cons,Bool.and_eq_true] at hg
      simp only [wideLaneCheck,Bool.and_eq_true] at hl
      rw [wideRoute,routeWord,wideStage_lane hg.1 hl.1,ih hg.2 hl.2]

theorem wideLaneCheck_valid {l : ℕ} {xs : List WideStage} {rs : Route}
    (hl : wideLaneCheck l xs rs=true) : ∀ p∈rs,stageValid p.2 p.1 := by
  induction xs generalizing rs with
  | nil =>
    cases rs
    · simp
    · contradiction
  | cons s xs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      simp only [wideLaneCheck,Bool.and_eq_true] at hl
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · have hh:=hl.1
        simp only [wideLaneStageCheck,decide_eq_true_eq] at hh
        exact hh.2.1
      · exact ih hl.2 p hp

/-- Actual whole-batch inclusion implies every lane's single ref check.
The lane's source, target, route, and retained map are explicitly checked;
nothing is assumed about the way the packed witness was produced. -/
theorem wideBenesRefCheck {WA WQ l n m P Q S : ℕ} {embed : Array ℕ}
    {xs : List WideStage} {rs : Route}
    (hg : xs.all wideStageCheck=true)
    (hwhole : WA &&& wideRoute WQ xs=WA)
    (hl : wideLaneCheck l xs rs=true)
    (ha : laneSlice WA 256 l=P &&& rectWord S S)
    (hq : laneSlice WQ 256 l=Q)
    (hm : allNat m (fun i=>S.testBit (embed[i]!%n) &&
      decide (routeMap rs (embed[i]!%n)<m))=true) :
    benesRefCheck n m P Q S embed rs=true := by
  have hi:=lane_and_inclusion (width:=256) (l:=l) hwhole
  rw [ha,wideRoute_lane hg hl,hq] at hi
  simp only [benesRefCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨⟨wideLaneCheck_valid hl,hm⟩,hi⟩

#print axioms wideRoute_lane
#print axioms wideBenesRefCheck
end SelectionProjection.Certificate
