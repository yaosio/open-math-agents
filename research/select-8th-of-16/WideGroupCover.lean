import WideSetRef
import Transpose16
import WordGroupMask
namespace SelectionProjection.Certificate

def wideBitRoute (W k : ℕ) : BitRoute → ℕ
  | []=>W
  | (d,M)::xs=>wideSwap (wideBitRoute W k xs) (repeatWord M 256 k) k d

theorem bitRouteWord_bound (rs : BitRoute) (w : ℕ) (hb:w<2^256)
    (h:∀ p∈rs,p.2<<<p.1<2^256) : bitRouteWord w rs<2^256 := by
  induction rs with
  | nil=>exact hb
  | cons p rs ih => exact swapMasked_bound (ih (fun p hp=>h p (List.mem_cons_of_mem _ hp))) (h p List.mem_cons_self)

theorem wideBitRoute_lane {W w k l : ℕ} {rs : BitRoute}
    (hl:l<2^k) (hb:w<2^256) (hw:LaneEq W w l)
    (h:∀ p∈rs,p.2<<<p.1<2^256) :
    LaneEq (wideBitRoute W k rs) (bitRouteWord w rs) l := by
  induction rs with
  | nil=>exact hw
  | cons p rs ih =>
    rcases p with ⟨d,M⟩
    have hh:∀ p∈rs,p.2<<<p.1<2^256:=fun p hp=>h p (List.mem_cons_of_mem _ hp)
    have hM:M<2^256 := by
      have hle:M≤M<<<d := by
        rw [Nat.shiftLeft_eq]
        exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      exact hle.trans_lt (h _ List.mem_cons_self)
    exact wideSwap_lane hl (bitRouteWord_bound rs w hb hh)
      (ih hh) (laneEq_const hM hl)

theorem transposeRoute_bound : ∀ p∈transposeRoute,p.2<<<p.1<2^256 := by
  intro p hp
  simp [transposeRoute] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> decide +kernel

def wideTranspose (W k : ℕ) : ℕ := wideBitRoute W k transposeRoute

theorem wideTranspose_lane {W w k l : ℕ} (hl:l<2^k)
    (hb:w<2^256) (hw:LaneEq W w l) :
    LaneEq (wideTranspose W k) (transposeWord16 w) l :=
  wideBitRoute_lane hl hb hw transposeRoute_bound

def wideGroupCover (WQ WS WE k : ℕ) (xs : DirectRoute) : ℕ :=
  let W:=wideRouteDirect WQ k xs
  ((W|||wideTranspose W k)&&&wideRect WS WS k)|||WE

theorem wideGroupCover_lane {WQ WS WE k l : ℕ} {xs : DirectRoute}
    (hl:l<2^k) (hv:xs.all (wideStageValid k)=true) :
    LaneEq (wideGroupCover WQ WS WE k xs)
      (wordGroupMask (routeWord (laneSlice WQ 256 l) (routeLane xs l))
        (transposeWord16 (routeWord (laneSlice WQ 256 l) (routeLane xs l)))
        (laneSlice WS 256 l) (laneSlice WE 256 l)) l := by
  let W:=routeWord (laneSlice WQ 256 l) (routeLane xs l)
  have hs:=wideValidRoute_lane hl hv
  have hw : LaneEq (wideRouteDirect WQ k xs) W l :=
    wideRouteDirect_lane hl (laneSlice_bound WQ 256 l) (laneEq_slice WQ l) hs
  have hb : W<2^256:=routeWord_bound _ _ (laneSlice_bound WQ 256 l) hs
  exact laneEq_or
    (laneEq_and (laneEq_or hw (wideTranspose_lane hl hb hw))
      (wideRect_lane hl (laneEq_slice WS l) (laneEq_slice WS l)))
    (laneEq_slice WE l)

#print axioms wideGroupCover_lane
end SelectionProjection.Certificate
