import Mathlib.Data.List.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic
namespace SegmentProfile

structure Profile where
  total : Int
  lo : Int
  hi : Int
  deriving DecidableEq

def zero : Profile := ⟨0,0,0⟩

def one (d:Int) : Profile := ⟨d,min 0 d,max 0 d⟩

def join (a b:Profile):Profile :=
  ⟨a.total+b.total,min a.lo (a.total+b.lo),max a.hi (a.total+b.hi)⟩

def width (a:Profile):Int := a.hi-a.lo

def profile : List Int → Profile
  | []=>zero
  | x::xs=>join (one x) (profile xs)

theorem join_assoc (a b c:Profile):join (join a b) c=join a (join b c) := by
  cases a;cases b;cases c
  simp only [join,Int.add_assoc]
  congr 1
  · omega
  · omega

theorem join_width_left (a b:Profile):width a≤width (join a b) := by
  simp [width,join]
  omega

theorem join_width_right (a b:Profile):width b≤width (join a b) := by
  simp [width,join]
  omega

def Sound (a:Profile):Prop := a.lo≤0 ∧ 0≤a.hi ∧ a.lo≤a.total ∧ a.total≤a.hi

theorem sound_join {a b:Profile} (ha:Sound a) (hb:Sound b):Sound (join a b) := by
  simp only [Sound,join] at *
  omega

theorem profile_sound (xs:List Int):Sound (profile xs) := by
  induction xs with
  | nil => simp [profile,Sound,zero]
  | cons x xs ih => exact sound_join (by simp [one,Sound] <;> omega) ih

theorem zero_join {a:Profile} (ha:Sound a):join zero a=a := by
  cases a
  simp [Sound,zero,join] at *
  omega

theorem join_zero {a:Profile} (ha:Sound a):join a zero=a := by
  cases a
  simp [Sound,zero,join] at *
  omega

theorem profile_append (xs ys:List Int):profile (xs++ys)=join (profile xs) (profile ys) := by
  induction xs with
  | nil => simp only [List.nil_append,profile];exact (zero_join (profile_sound ys)).symm
  | cons x xs ih => simp only [List.cons_append,profile,ih,join_assoc]

theorem prefix_total (xs:List Int) (i:Nat):
    (profile xs).lo≤(xs.take i).sum ∧ (xs.take i).sum≤(profile xs).hi := by
  induction xs generalizing i with
  | nil => simp [profile,zero]
  | cons x xs ih =>
    cases i with
    | zero => have H:=profile_sound (x::xs); simp at *;exact ⟨H.1,H.2.1⟩
    | succ i =>
      have H:=ih i
      simp only [List.take_succ_cons,List.sum_cons,profile,join,one]
      omega

theorem extrema_attained (xs:List Int):
    (∃ i≤xs.length,(xs.take i).sum=(profile xs).lo) ∧
    (∃ i≤xs.length,(xs.take i).sum=(profile xs).hi) := by
  induction xs with
  | nil => exact ⟨⟨0,by simp,by rfl⟩,⟨0,by simp,by rfl⟩⟩
  | cons x xs ih =>
    obtain ⟨⟨i,hi,hlo⟩,⟨j,hj,hhi⟩⟩ := ih
    constructor
    · by_cases H:min 0 x≤x+(profile xs).lo
      · by_cases X:0≤x
        · refine ⟨0,by simp,?_⟩
          simp [profile,join,one,min_eq_left X,min_eq_left H] <;> omega
        · refine ⟨1,by simp,?_⟩
          simp [profile,join,one,min_eq_right (by omega:x≤0),min_eq_left H] <;> omega
      · refine ⟨i+1,by simp;omega,?_⟩
        simp only [List.take_succ_cons,List.sum_cons,hlo,profile,join,one]
        omega
    · by_cases H:x+(profile xs).hi≤max 0 x
      · by_cases X:0≤x
        · refine ⟨1,by simp,?_⟩
          simp [profile,join,one,max_eq_right X,max_eq_left H] <;> omega
        · refine ⟨0,by simp,?_⟩
          simp [profile,join,one,max_eq_left (by omega:x≤0),max_eq_left H] <;> omega
      · refine ⟨j+1,by simp;omega,?_⟩
        simp only [List.take_succ_cons,List.sum_cons,hhi,profile,join,one]
        omega

theorem width_monotone_append_left (xs ys:List Int):
    width (profile xs)≤width (profile (xs++ys)) := by rw [profile_append];exact join_width_left _ _

theorem width_monotone_append_right (xs ys:List Int):
    width (profile ys)≤width (profile (xs++ys)) := by rw [profile_append];exact join_width_right _ _

theorem any_segment_lower_bound (pre seg post:List Int):
    width (profile seg)≤width (profile (pre++seg++post)) := by
  exact le_trans (width_monotone_append_right pre seg) (width_monotone_append_left (pre++seg) post)

theorem any_block_lower_bound {blocks:List (List Int)} {seg:List Int} (h:seg∈blocks):
    width (profile seg)≤width (profile blocks.flatten) := by
  induction blocks with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.mem_cons] at h
    simp only [List.flatten_cons]
    rcases h with rfl|h
    · exact width_monotone_append_left _ _
    · exact le_trans (ih h) (width_monotone_append_right _ _)

theorem permutation_lower_bound {blocks other:List (List Int)} {seg:List Int}
    (h:blocks.Perm other) (hs:seg∈blocks):
    width (profile seg)≤width (profile other.flatten) :=
  any_block_lower_bound (h.mem_iff.mp hs)

-- A narrower prefix (with the same accumulated total) stays narrower after
-- the same suffix. Thus range domination is exact at a fixed used-segment
-- subset in a reordering search.
def Dominates (p q:Profile):Prop :=
  p.total=q.total ∧ q.lo≤p.lo ∧ p.hi≤q.hi

theorem dominates_join {p q:Profile} (d:Dominates p q) (s:Profile):
    Dominates (join p s) (join q s) := by
  simp only [Dominates,join] at *;omega

theorem dominates_width {p q:Profile} (d:Dominates p q):width p≤width q := by
  unfold Dominates width at *;omega

end SegmentProfile
#print axioms SegmentProfile.permutation_lower_bound
#print axioms SegmentProfile.dominates_join

#print axioms SegmentProfile.extrema_attained
