import WideStageDirect
import Transpose16
namespace SelectionProjection.Certificate

/-- A bit-plane view stores one bit of every record contiguously.
A single lane-routing switch can then exchange the same two records
across every bitplane using just a repeated low-endpoint mask. -/
def planeStage (W width k d M : ℕ) : ℕ :=
  swapMasked W (repeatWord M width k) d

theorem shiftLeft_or' (a b d:ℕ) :
    (a|||b)<<<d=(a<<<d)|||(b<<<d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftLeft,Nat.testBit_or]
  cases decide (d≤i) <;> simp

theorem repeatWord_shift (M w k d : ℕ) :
    repeatWord M w k <<< d=repeatWord (M<<<d) w k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    simp only [repeatWord,shiftLeft_or']
    rw [←ih]
    simp only [Nat.shiftLeft_eq,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem repeatWord_disjoint {M w k d:ℕ}
    (hb:M<<<d<2^w) (h:M&&&(M<<<d)=0) :
    repeatWord M w k &&& (repeatWord M w k<<<d)=0 := by
  rw [repeatWord_shift]
  have hM:M<2^w:=by
    rw [Nat.shiftLeft_eq] at hb
    exact (Nat.le_mul_of_pos_right M (Nat.two_pow_pos d)).trans_lt hb
  apply (and_eq_zero_iff_bits _ _).mpr
  intro i hi
  rw [repeatWord_bit hM] at hi
  rw [repeatWord_bit hb]
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hi
  simp [hi.1,(and_eq_zero_iff_bits _ _).mp h _ hi.2]

theorem planeStage_slice {W width k d M p : ℕ}
    (hp:p<2^k) (hb:M<<<d<2^width) (h:M&&&(M<<<d)=0) :
    laneSlice (planeStage W width k d M) width p=
    swapMasked (laneSlice W width p) M d := by
  have hM:M<2^width:=by
    rw [Nat.shiftLeft_eq] at hb
    exact (Nat.le_mul_of_pos_right M (Nat.two_pow_pos d)).trans_lt hb
  unfold planeStage
  apply swapMasked_lane (repeatWord_disjoint hb h) h hb
  · exact repeatWord_slice hM hp
  · rw [repeatWord_shift]
    exact repeatWord_slice hb hp

def planeStageValid (width:ℕ) (r:ℕ×ℕ) : Bool :=
  decide (r.2<<<r.1<2^width ∧ r.2&&&(r.2<<<r.1)=0)

def planeRoute (W width k:ℕ) : Route→ℕ
  | []=>W
  | r::rs=>planeStage (planeRoute W width k rs) width k r.1 r.2

theorem planeRoute_slice {W width k p:ℕ} {rs:Route}
    (hp:p<2^k) (hv:rs.all (planeStageValid width)=true) :
    laneSlice (planeRoute W width k rs) width p=
    bitRouteWord (laneSlice W width p) rs := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    simp only [List.all_cons,Bool.and_eq_true,planeStageValid,decide_eq_true_eq] at hv
    rw [planeRoute,planeStage_slice hp hv.1.1 hv.1.2,ih hv.2,bitRouteWord]

theorem planeRoute_index_bound {width i:ℕ} {rs:Route}
    (hi:i<width) (hv:rs.all (planeStageValid width)=true) :
    bitRouteMap rs i<width := by
  induction rs generalizing i with
  | nil=>exact hi
  | cons r rs ih=>
    rcases r with ⟨d,M⟩
    simp only [List.all_cons,Bool.and_eq_true,planeStageValid,decide_eq_true_eq] at hv
    unfold bitRouteMap
    apply ih _ hv.2
    split
    · rename_i hb
      by_contra! he
      have hfalse:=Nat.testBit_lt_two_pow (hv.1.1.trans_le (Nat.pow_le_pow_right (by decide) he))
      have htrue:(M<<<d).testBit (d+i)=true:=by
        simp [Nat.testBit_shiftLeft,hb]
      rw [htrue] at hfalse
      contradiction
    · split
      · omega
      · exact hi

theorem planeRoute_bit {W width k p i:ℕ} {rs:Route}
    (hp:p<2^k) (hi:i<width)
    (hv:rs.all (planeStageValid width)=true) :
    (planeRoute W width k rs).testBit (width*p+i)=
    W.testBit (width*p+bitRouteMap rs i) := by
  have h:=congrArg (fun a:ℕ=>a.testBit i) (planeRoute_slice (W:=W) hp hv)
  rw [bitRouteWord_bit] at h
  · simpa [laneSlice_bit,hi,planeRoute_index_bound hi hv] using h
  · intro r hr
    have h':=List.all_eq_true.mp hv r hr
    exact (of_decide_eq_true h').2

#print axioms planeRoute_bit
#print axioms planeRoute_slice
end SelectionProjection.Certificate
