import Mathlib.Tactic
import Mathlib.Data.Fintype.Powerset
open Finset
namespace GridGeometry

def indexAP {m : ℕ} (f : Fin 4 → Fin m) (i : Fin 4) : Prop :=
  ∃ a b c : Fin 4, a ≠ i ∧ b ≠ i ∧ c ≠ i ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
  (f a).val + (f c).val = 2*(f b).val

def targetAP {m : ℕ} (f : Fin 4 → Fin m) (i : Fin 4) : Prop :=
  if i = 0 then (f 1).val + (f 3).val = 2*(f 2).val else
  if i = 1 then (f 0).val + (f 3).val = 2*(f 2).val else
  if i = 2 then (f 0).val + (f 3).val = 2*(f 1).val else
  (f 0).val + (f 2).val = 2*(f 1).val

theorem indexAP_iff {m : ℕ} (f : Fin 4 → Fin m) (hf : StrictMono f) (i : Fin 4) :
    indexAP f i ↔ targetAP f i := by
  have h01 := hf (show (0:Fin 4)<1 by decide)
  have h12 := hf (show (1:Fin 4)<2 by decide)
  have h23 := hf (show (2:Fin 4)<3 by decide)
  change (f 0).val < (f 1).val at h01
  change (f 1).val < (f 2).val at h12
  change (f 2).val < (f 3).val at h23
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,hab,hac,hbc,h⟩
    fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp_all [targetAP] <;> omega
  · intro h
    fin_cases i
    · exact ⟨1,2,3,by decide,by decide,by decide,by decide,by decide,by decide,by simpa [targetAP] using h⟩
    · exact ⟨0,2,3,by decide,by decide,by decide,by decide,by decide,by decide,by simpa [targetAP] using h⟩
    · exact ⟨0,1,3,by decide,by decide,by decide,by decide,by decide,by decide,by simpa [targetAP] using h⟩
    · exact ⟨0,1,2,by decide,by decide,by decide,by decide,by decide,by decide,by simpa [targetAP] using h⟩

noncomputable def countIndex {m : ℕ} (f : Fin 4 → Fin m) : ℕ := by
  classical exact (univ.filter (targetAP f)).card

theorem countIndex_eq {m : ℕ} (f : Fin 4 → Fin m) :
    countIndex f =
    (if (f 1).val + (f 3).val = 2*(f 2).val then 1 else 0) +
    (if (f 0).val + (f 3).val = 2*(f 2).val then 1 else 0) +
    (if (f 0).val + (f 3).val = 2*(f 1).val then 1 else 0) +
    (if (f 0).val + (f 2).val = 2*(f 1).val then 1 else 0) := by
  classical
  simp only [countIndex,card_eq_sum_ones,sum_filter,Fin.sum_univ_succ,targetAP]
  simp [Nat.add_assoc]

theorem countIndex_le {m : ℕ} (f : Fin 4 → Fin m) (hf : StrictMono f) :
    countIndex f ≤ 2 := by
  have h01 := hf (show (0:Fin 4)<1 by decide)
  have h12 := hf (show (1:Fin 4)<2 by decide)
  have h23 := hf (show (2:Fin 4)<3 by decide)
  change (f 0).val < (f 1).val at h01
  change (f 1).val < (f 2).val at h12
  change (f 2).val < (f 3).val at h23
  rw [countIndex_eq]
  split_ifs <;> omega

theorem countIndex_two {m : ℕ} (f : Fin 4 → Fin m) (hf : StrictMono f) :
    countIndex f = 2 ↔
    ∃ t : ℕ, 0<t ∧ (
      ((f 1).val = (f 0).val+t ∧ (f 2).val = (f 0).val+2*t ∧ (f 3).val = (f 0).val+3*t) ∨
      ((f 1).val = (f 0).val+t ∧ (f 2).val = (f 0).val+2*t ∧ (f 3).val = (f 0).val+4*t) ∨
      ((f 1).val = (f 0).val+2*t ∧ (f 2).val = (f 0).val+3*t ∧ (f 3).val = (f 0).val+4*t)) := by
  have h01 := hf (show (0:Fin 4)<1 by decide)
  have h12 := hf (show (1:Fin 4)<2 by decide)
  have h23 := hf (show (2:Fin 4)<3 by decide)
  change (f 0).val < (f 1).val at h01
  change (f 1).val < (f 2).val at h12
  change (f 2).val < (f 3).val at h23
  rw [countIndex_eq]
  constructor
  · intro h
    use (f 2).val-(f 1).val
    split_ifs at h <;> omega
  · rintro ⟨t,ht,h|h|h⟩ <;> split_ifs <;> omega

#print axioms indexAP_iff
#print axioms countIndex_two
end GridGeometry
