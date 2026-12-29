import CycleSigns
import Mathlib.Tactic

namespace OrthSlot
open Equiv
variable {n : Nat} (P : Fin 3 → Equiv.Perm (Fin n)) (s : Fin 3 → Fin n → Bool)

def source (f : Fin 3) (v : Fin n) (out : Bool) : Fin n :=
  if out then v else (P f).symm v
def target (f : Fin 3) (v : Fin n) (out : Bool) : Fin n :=
  P f (source P f v out)
def sign (f : Fin 3) (v : Fin n) (out : Bool) : Bool :=
  if out then s f v else !(s f v)
def group (f : Fin 3) : Int := if f = 0 then 0 else 1
def cat (f : Fin 3) (v : Fin n) (out : Bool) : Int :=
  if s f (source P f v out) = s f (target P f v out) then 1
  else if s f (source P f v out) then 2 else 0
def mid (f : Fin 3) (v : Fin n) (out : Bool) : Int :=
  4*((source P f v out : Nat) + (target P f v out : Nat)) +
    if source P f v out = target P f v out then (if out then -1 else 1) else 0
def key (f : Fin 3) (v : Fin n) (out : Bool) : Int :=
  400*(n+1)*group f + 100*(n+1)*cat P s f v out + mid P f v out

lemma group_bounds (f : Fin 3) : 0 ≤ group f ∧ group f ≤ 1 := by
  unfold group
  split <;> omega
lemma cat_bounds (f : Fin 3) (v : Fin n) (out : Bool) :
    0 ≤ cat P s f v out ∧ cat P s f v out ≤ 2 := by
  unfold cat
  split <;> (try split) <;> omega
lemma mid_bounds (f : Fin 3) (v : Fin n) (out : Bool) :
    -1 ≤ mid P f v out ∧ mid P f v out ≤ 8*(n: Int)+1 := by
  have a := (source P f v out).isLt
  have b := (target P f v out).isLt
  unfold mid
  split <;> (try split) <;> omega

lemma group_lt (f g : Fin 3) (v w : Fin n) (o p : Bool) (h : group f < group g) :
    key P s f v o < key P s g w p := by
  have a := group_bounds f
  have b := group_bounds g
  have hf : group f = 0 := by omega
  have hg : group g = 1 := by omega
  have c := cat_bounds P s f v o
  have d := cat_bounds P s g w p
  have e := mid_bounds P f v o
  have j := mid_bounds P g w p
  have c' : 100*((n:Int)+1)*cat P s f v o ≤ 100*((n:Int)+1)*2 := by
    exact mul_le_mul_of_nonneg_left c.2 (by positivity)
  have d' : 0 ≤ 100*((n:Int)+1)*cat P s g w p := mul_nonneg (by positivity) d.1
  unfold key
  rw [hf,hg]
  push_cast
  omega

lemma cat_lt (f g : Fin 3) (v w : Fin n) (o p : Bool) (hg : group f = group g)
    (hc : cat P s f v o < cat P s g w p) :
    key P s f v o < key P s g w p := by
  have e := mid_bounds P f v o
  have j := mid_bounds P g w p
  have hc' : 100*((n:Int)+1)*(cat P s f v o + 1) ≤
      100*((n:Int)+1)*cat P s g w p :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  unfold key
  rw [hg]
  push_cast
  rw [mul_add,mul_one] at hc'
  omega

lemma out_key (f : Fin 3) (v : Fin n) (h : P f v ≠ v) :
    key P s f v true = key P s f (P f v) false := by
  simp [key,cat,mid,source,target,h,Ne.symm h]

theorem order (h : ∀ f v, s f v = s f (P f v) → s f v = false ∧ P f v ≤ v)
    (f g : Fin 3) (v : Fin n) (o p : Bool)
    (hf : sign s f v o = false) (hg : sign s g v p = true)
    (same : group f = group g) :
    key P s f v o < key P s g v p := by
  have neg_props (f : Fin 3) (o : Bool) (hz : sign s f v o = false) :
      cat P s f v o ≤ 1 ∧ (cat P s f v o = 1 → mid P f v o < 8*(v:Nat)) := by
    cases o
    · have sv : s f v = true := by simpa [sign] using hz
      have he : s f ((P f).symm v) ≠ s f v := by
        intro eq
        have q := h f ((P f).symm v) (by simpa using eq)
        rw [eq,sv] at q
        exact Bool.noConfusion q.1
      have hm : s f ((P f).symm v) = false := by
        cases t : s f ((P f).symm v) <;> simp_all
      simp [cat,source,target,he,hm,sv]
    · have sv : s f v = false := by simpa [sign] using hz
      by_cases he : s f v = s f (P f v)
      · have le := (h f v he).2
        have hle : (P f v).val ≤ v.val := le
        refine ⟨by simp [cat,source,target,he],?_⟩
        intro _
        change 4*((v.val : Int)+((P f v).val : Int)) + (if v = P f v then -1 else 0) < 8*(v.val : Int)
        by_cases eq : v = P f v
        · rw [if_pos eq,← eq]
          omega
        · have lt : (P f v).val < v.val := lt_of_le_of_ne hle (fun a => eq (Fin.ext a.symm))
          rw [if_neg eq]
          omega
      · have hm : s f (P f v) = true := by
          cases t : s f (P f v) <;> simp_all
        simp [cat,source,target,he,sv,hm]
  have pos_props (f : Fin 3) (o : Bool) (hz : sign s f v o = true) :
      1 ≤ cat P s f v o ∧ (cat P s f v o = 1 → 8*(v:Nat) < mid P f v o) := by
    cases o
    · have sv : s f v = false := by simpa [sign] using hz
      by_cases he : s f ((P f).symm v) = s f v
      · have le := (h f ((P f).symm v) (by simpa using he)).2
        have hle : v.val ≤ ((P f).symm v).val := by simpa using le
        refine ⟨by simp [cat,source,target,he],?_⟩
        intro _
        have ht : target P f v false = v := by simp [target,source]
        unfold mid
        rw [ht]
        change 8*(v.val : Int) < 4*((((P f).symm v).val : Int)+(v.val : Int)) + (if (P f).symm v = v then 1 else 0)
        by_cases eq : (P f).symm v = v
        · rw [if_pos eq,eq]
          omega
        · have lt : v.val < ((P f).symm v).val := lt_of_le_of_ne hle (fun a => eq (Fin.ext a.symm))
          rw [if_neg eq]
          omega
      · have hm : s f ((P f).symm v) = true := by
          cases t : s f ((P f).symm v) <;> simp_all
        simp [cat,source,target,he,hm,sv]
    · have sv : s f v = true := by simpa [sign] using hz
      have he : s f v ≠ s f (P f v) := fun eq => by have z := (h f v eq).1; simp [sv] at z
      have hm : s f (P f v) = false := by
        cases t : s f (P f v) <;> simp_all
      simp [cat,source,target,he,sv,hm]
  obtain ⟨nf,nm⟩ := neg_props f o hf
  obtain ⟨pg,pm⟩ := pos_props g p hg
  by_cases equal : cat P s f v o = cat P s g v p
  · have h1 : cat P s f v o = 1 := by omega
    have h2 : cat P s g v p = 1 := by omega
    have l := nm h1
    have r := pm h2
    unfold key
    rw [same,equal]
    omega
  · exact cat_lt P s f g v v o p same (by omega)

#print axioms order
#print axioms out_key
end OrthSlot
