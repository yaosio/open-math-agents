import IndexSwapMask
import PlaneExtract
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral

def coordStageValid (t:ℕ) (r:ℕ×ℕ):Bool:=decide (r.1<r.2 ∧ r.2<t)

def coordRouteWord (W t:ℕ) : Route→ℕ
  | []=>W
  | (a,b)::rs=>idxSwap (coordRouteWord W t rs) t a b

def coordRouteIndex : Route→ℕ→ℕ
  | [],x=>x
  | (a,b)::rs,x=>coordRouteIndex rs (idxSwapIndex a b x)

def coordRouteBit : Route→ℕ→ℕ
  | [],i=>i
  | (a,b)::rs,i=>swapCoord a b (coordRouteBit rs i)

theorem coordRouteIndex_bound {t x:ℕ} {rs:Route} (hx:x<2^t)
    (h:rs.all (coordStageValid t)=true) : coordRouteIndex rs x<2^t := by
  induction rs generalizing x with
  | nil=>exact hx
  | cons r rs ih=>
    rcases r with ⟨a,b⟩
    simp only [List.all_cons,Bool.and_eq_true,coordStageValid,decide_eq_true_eq] at h
    exact ih (idxSwapIndex_bound (h.1.1.trans h.1.2) h.1.2 hx) h.2

theorem coordRouteWord_bit {W t x:ℕ} {rs:Route} (hx:x<2^t)
    (h:rs.all (coordStageValid t)=true):
    (coordRouteWord W t rs).testBit x=W.testBit (coordRouteIndex rs x) := by
  induction rs generalizing x with
  | nil=>rfl
  | cons r rs ih=>
    rcases r with ⟨a,b⟩
    simp only [List.all_cons,Bool.and_eq_true,coordStageValid,decide_eq_true_eq] at h
    rw [coordRouteWord,idxSwap_bit h.1.1 h.1.2 hx,ih (idxSwapIndex_bound (h.1.1.trans h.1.2) h.1.2 hx) h.2,coordRouteIndex]

theorem coordRouteIndex_bit {t x i:ℕ} {rs:Route}
    (h:rs.all (coordStageValid t)=true):
    (coordRouteIndex rs x).testBit i=x.testBit (coordRouteBit rs i) := by
  induction rs generalizing x i with
  | nil=>rfl
  | cons r rs ih=>
    rcases r with ⟨a,b⟩
    simp only [List.all_cons,Bool.and_eq_true,coordStageValid,decide_eq_true_eq] at h
    rw [coordRouteIndex,ih h.2,idxSwapIndex_bit h.1.1.ne,coordRouteBit]

/-- Checking only the logarithmic number of index bit positions certifies
the entire packed-record matrix transposition. -/
def coordTransposeCheck (k b:ℕ) (rs:Route):Bool:=
  rs.all (coordStageValid (k+b)) &&
  (List.range (k+b)).all (fun i=>decide (coordRouteBit rs i=if i<b then k+i else i-b))

theorem coordTransposeIndex {k b l p:ℕ} {rs:Route}
    (hl:l<2^k) (hp:p<2^b) (hc:coordTransposeCheck k b rs=true):
    coordRouteIndex rs (2^k*p+l)=2^b*l+p := by
  simp only [coordTransposeCheck,Bool.and_eq_true] at hc
  obtain ⟨hv,hcoord⟩:=hc
  simp only [List.all_eq_true,decide_eq_true_eq,List.mem_range] at hcoord
  have hx:2^k*p+l<2^(k+b):=by
    rw [Nat.pow_add]
    have h1:=Nat.mul_lt_mul_of_pos_left hp (Nat.two_pow_pos k)
    have h2:2^k*(p+1)≤2^k*2^b:=Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at h2
    omega
  have hy:2^b*l+p<2^(k+b):=by
    rw [Nat.add_comm k b,Nat.pow_add]
    have h2:2^b*(l+1)≤2^b*2^k:=Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at h2
    omega
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi:i<k+b
  · rw [coordRouteIndex_bit (t:=k+b) hv,hcoord i hi]
    by_cases hb:i<b
    · rw [if_pos hb,Nat.testBit_two_pow_mul_add p hl _,Nat.testBit_two_pow_mul_add l hp _]
      simp [hb,show ¬k+i<k by omega,show k+i-k=i by omega]
    · rw [if_neg hb,Nat.testBit_two_pow_mul_add p hl _,Nat.testBit_two_pow_mul_add l hp _]
      simp [hb,show i-b<k by omega]
  · have hx0:=Nat.testBit_lt_two_pow ((coordRouteIndex_bound hx hv).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : k+b≤i)))
    have hy0:=Nat.testBit_lt_two_pow (hy.trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : k+b≤i)))
    rw [hx0,hy0]

theorem coordTranspose_extract {W k b l:ℕ} {rs:Route}
    (hl:l<2^k) (hc:coordTransposeCheck k b rs=true):
    planeWord (coordRouteWord W (k+b) rs) (2^k) l (2^b)=
    laneSlice W (2^b) l := by
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp:p<2^b
  · rw [planeWord_bit,laneSlice_bit]
    simp only [hp,decide_true,Bool.true_and,Bool.and_true]
    have hv:rs.all (coordStageValid (k+b))=true:=by
      simp only [coordTransposeCheck,Bool.and_eq_true] at hc
      exact hc.1
    have hx:2^k*p+l<2^(k+b):=by
      rw [Nat.pow_add]
      have h2:2^k*(p+1)≤2^k*2^b:=Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at h2
      omega
    rw [coordRouteWord_bit hx hv,coordTransposeIndex hl hp hc]
  · simp [planeWord_bit,laneSlice_bit,hp]

#print axioms coordTranspose_extract
end SelectionProjection.Certificate.WideGeneral
