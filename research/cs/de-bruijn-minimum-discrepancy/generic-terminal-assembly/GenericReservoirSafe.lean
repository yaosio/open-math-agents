import GenericAssembly
import Mathlib.Tactic
namespace GenericReservoirSafe
open GenericRegister GenericFree GenericReservoirStar
open Finset

def hist {n k:Nat} (s:State n k) (a:Fin (k+1)):Int:=∑ i,if s i=a then 1 else 0

theorem hist_nonneg {n k:Nat} (s:State n k) (a:Fin (k+1)):0≤hist s a:=by
  apply Finset.sum_nonneg;intro i hi;split <;> omega

theorem hist_total {n k:Nat} (s:State n k):∑ a,hist s a=(n+1:Int):=by
  classical
  unfold hist
  rw [Finset.sum_comm]
  simp

theorem hist_pos {n k:Nat} (s:State n k) {a:Fin (k+1)}
    {i:Fin (n+1)} (h:s i=a):1≤hist s a:=by
  have H: (if s i=a then (1:Int) else 0)≤∑ j:Fin (n+1),if s j=a then (1:Int) else 0 :=
    Finset.single_le_sum (f:=fun j=>if s j=a then (1:Int) else 0) (fun j hj=>by split <;> omega) (Finset.mem_univ i)
  simpa [h,hist] using H

theorem free_pair {n k:Nat} (hk:2≤k) {s:State n k} (hf:Free s) (a:Fin (k+1)):
    ∃ i,s i=a ∨ s i=a+1:=by
  classical
  by_contra H
  have E:Missing s a∧Missing s (a+1):=by
    constructor <;> intro i hi <;> apply H <;> exact ⟨i,by tauto⟩
  exact free_no_pair hk hf Equiv.Perm.SameCycle.rfl a E

theorem pair_mass {n k:Nat} (hk:2≤k) {s:State n k} (hf:Free s) (a:Fin (k+1)):
    1≤hist s a+hist s (a+1):=by
  obtain ⟨i,H|H⟩:=free_pair hk hf a
  · linarith [hist_pos s H,hist_nonneg s (a+1)]
  · linarith [hist_pos s H,hist_nonneg s a]

theorem singleton_mass {n k:Nat} (hk:4≤k) {s:State n k} (hf:Free s) (a:Fin (k+1)):
    hist s a≤(n+1:Int)-2:=by
  classical
  let e:Fin 5→Fin (k+1):=fun i=>a+⟨i.val,by have :=i.isLt;omega⟩
  have he:Function.Injective e:=by
    intro i j H
    have V:=congrArg Fin.val (add_left_cancel H)
    exact Fin.ext V
  have eq0:e 0=a:=by simp [e]
  have eq12:e 1+1=e 2:=by
    unfold e;rw [add_assoc];congr 1
    apply Fin.ext
    simp [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt (show 1<k+1 by omega),Nat.mod_eq_of_lt (show 1+1<k+1 by omega)]
  have eq34:e 3+1=e 4:=by
    unfold e;rw [add_assoc];congr 1
    apply Fin.ext
    simp [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt (show 1<k+1 by omega),Nat.mod_eq_of_lt (show 3+1<k+1 by omega)]
  have H1:=pair_mass (by omega) hf (e 1)
  have H2:=pair_mass (by omega) hf (e 3)
  rw [eq12] at H1;rw [eq34] at H2
  have H:(∑ i:Fin 5,hist s (e i))≤n+1:=by
    rw [←Finset.sum_image (fun i _ j _ H=>he H),←hist_total s]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x hx hn=>hist_nonneg s x)
  simp only [Fin.sum_univ_five,eq0] at H
  linarith

def interval {k:Nat} (a:Fin (k+1)) (j:Nat):Finset (Fin (k+1)):=
  Finset.univ.filter (fun b=>(b-a).val<j)

theorem interval_mem {k:Nat} (a b:Fin (k+1)) (j:Nat):
    b∈interval a j↔(b-a).val<j:=by simp [interval]

theorem mass_bounds {n k:Nat} (hk:4≤k) {s:State n k} (hf:Free s)
    (a:Fin (k+1)) (j:Nat) (hj:2≤j) (hjk:j≤k-1):
    1≤∑ b∈interval a j,hist s b ∧
      (∑ b∈interval a j,hist s b)≤(n+1:Int)-1:=by
  classical
  have h1:(1:Fin (k+1)).val=1:=by cases k with | zero=>omega | succ k=>exact Fin.val_one k
  have ha:a∈interval a j:=by rw [interval_mem,sub_self];change 0<j;omega
  have hb:a+1∈interval a j:=by
    rw [interval_mem,show a+1-a=1 by abel,h1];omega
  obtain ⟨i,H⟩:=free_pair (by omega) hf a
  have hlow:1≤∑ b∈interval a j,hist s b:=by
    rcases H with E|E
    · exact le_trans (hist_pos s E) (Finset.single_le_sum (fun x _=>hist_nonneg s x) ha)
    · exact le_trans (hist_pos s E) (Finset.single_le_sum (fun x _=>hist_nonneg s x) hb)
  -- The preceding proof did not use any assumption about other letters.
  -- A pair of consecutive letters in the complement gives its mass.
  let c:Fin (k+1):=a+⟨j,by omega⟩
  have hc:c∉interval a j:=by
    rw [interval_mem];dsimp [c]
    rw [show a+⟨j,by omega⟩-a=(⟨j,by omega⟩:Fin (k+1)) by abel]
    simp
  have hd:c+1∉interval a j:=by
    rw [interval_mem];dsimp [c]
    rw [show a+⟨j,by omega⟩+1-a=(⟨j,by omega⟩:Fin (k+1))+1 by abel]
    simp only [Fin.val_add,h1,Fin.val_mk,Nat.mod_eq_of_lt (show j+1<k+1 by omega)]
    omega
  obtain ⟨i2,H2⟩:=free_pair (by omega) hf c
  have Hex:∃ b,b∉interval a j∧1≤hist s b:=by
    rcases H2 with E|E
    · exact ⟨c,hc,hist_pos s E⟩
    · exact ⟨c+1,hd,hist_pos s E⟩
  obtain ⟨b,hb0,hb1⟩:=Hex
  have HH:(∑ x∈insert b (interval a j),hist s x)≤n+1:=by
    rw [←hist_total s]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro x hx hx';exact hist_nonneg s x
  rw [Finset.sum_insert hb0] at HH
  exact ⟨hlow,by linarith⟩

/-- Width n+1 reservoir box for an alphabet k+1>=5. Singleton
    intervals use [0,n+1], all other noncomplement intervals use
    [their size,their size+n+1]. Complement intervals follow by mass. -/
def Safe {n k:Nat} (s:State n k) (z:Fin (k+1)→Int):Prop :=
  (∀ a,0≤z a) ∧ (∑ a,z a)=k+1 ∧
  (∀ a,0≤hist s a+z a ∧ hist s a+z a≤n+1) ∧
  ∀ a j,2≤j→j≤k-1→
    ((interval a j).card:Int)≤∑ b∈interval a j,(hist s b+z b) ∧
    (∑ b∈interval a j,(hist s b+z b))≤(interval a j).card+(n+1:Int)

theorem free_safe {n k:Nat} (hk:4≤k) (s:State n k) (hf:Free s) (a d:Fin (k+1)):
    Safe s (GenericReservoirStar.star a d):=by
  refine ⟨fun b=>nonnegative a d b,by simpa using buffer_mass a d,?_,?_⟩
  · intro b
    exact singleton_safe (hist s) (n+1) b a d (hist_nonneg s b) (singleton_mass hk hf b)
  · intro b j hj hjk
    obtain ⟨hl,hu⟩:=mass_bounds hk hf b j hj hjk
    have H:=interval_safe (interval b j) (hist s) (n+1) hl hu a d
    exact ⟨H.1,by linarith [H.2]⟩
end GenericReservoirSafe
#print axioms GenericReservoirSafe.free_safe
