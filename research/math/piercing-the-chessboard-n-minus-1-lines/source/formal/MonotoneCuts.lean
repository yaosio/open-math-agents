-- Elementary finite-slope interval theorem. Compiled with pinned Mathlib.
import MonotoneTurn
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic

namespace ChessboardHelper
private theorem rat_cross_lt {a b c d : ℤ} (hb : 0<b) (hd : 0<d) :
    (a:ℚ)/(b:ℚ) < (c:ℚ)/(d:ℚ) ↔ a*d<c*b := by
  have hbq : (0:ℚ)<(b:ℚ) := by exact_mod_cast hb
  have hdq : (0:ℚ)<(d:ℚ) := by exact_mod_cast hd
  rw [div_lt_iff₀ hbq, div_mul_eq_mul_div, lt_div_iff₀ hdq]
  exact_mod_cast (show ((a:ℚ)*(d:ℚ) < (c:ℚ)*(b:ℚ)) ↔ _ from Iff.rfl)

private theorem rat_cross_le {a b c d : ℤ} (hb : 0<b) (hd : 0<d) :
    (a:ℚ)/(b:ℚ) ≤ (c:ℚ)/(d:ℚ) ↔ a*d≤c*b := by
  have hbq : (0:ℚ)<(b:ℚ) := by exact_mod_cast hb
  have hdq : (0:ℚ)<(d:ℚ) := by exact_mod_cast hd
  rw [div_le_iff₀ hbq, div_mul_eq_mul_div, le_div_iff₀ hdq]
  exact_mod_cast (show ((a:ℚ)*(d:ℚ) ≤ (c:ℚ)*(b:ℚ)) ↔ _ from Iff.rfl)

theorem finite_monotone_cuts {ι : Type*} [Fintype ι] [LinearOrder ι]
    (n : ℕ) (hn : 1 ≤ n) (x y : ι → ℤ)
    (hmono : ∀ i j, i < j →
      0 ≤ x j-x i ∧ 0 ≤ y j-y i ∧ 0 < (x j-x i)+(y j-y i))
    (hbound : ∀ i j, i < j → (x j-x i)+(y j-y i) ≤ 2*(n:ℤ)) :
    (∃ A B : ℤ, 0<A ∧ B<0 ∧ A-B≤4*(n:ℤ) ∧
      ∀ i j, A*(x i-x j)+B*(y i-y j)<A-B) ∨
    (∃ i j k, i<j ∧ j<k ∧
      (x j-x i)+(y j-y i)+(x k-x j)+(y k-y j) ≤
      |(x j-x i)*(y k-y j)-(y j-y i)*(x k-x j)|) := by
  classical
  let pairs := ((Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι)).filter
      (fun z : ι × ι => z.1 < z.2)
  let len (z : ι × ι) : ℤ := (x z.2-x z.1)+(y z.2-y z.1)
  let dy (z : ι × ι) : ℤ := y z.2-y z.1
  let lo (z : ι × ι) : ℚ := ((dy z-1:ℤ):ℚ)/(len z:ℚ)
  let hi (z : ι × ι) : ℚ := ((dy z+1:ℤ):ℚ)/(len z:ℚ)
  have hpairs : ∀ z : ι × ι, z ∈ pairs ↔ z.1 < z.2 := by
    intro z
    simp [pairs]
  have hlen : ∀ z ∈ pairs, 0 < len z := by
    intro z hz
    exact (hmono _ _ ((hpairs z).1 hz)).2.2
  have hlen' : ∀ z ∈ pairs, len z ≤ 2*(n:ℤ) := by
    intro z hz
    exact hbound _ _ ((hpairs z).1 hz)
  have hdy : ∀ z ∈ pairs, 0≤dy z ∧ dy z≤len z := by
    intro z hz
    obtain ⟨hx,hy,_⟩ := hmono _ _ ((hpairs z).1 hz)
    dsimp [dy,len]
    omega
  have hlo1 : ∀ z ∈ pairs, lo z < 1 := by
    intro z hz
    have hL : (0:ℚ)<(len z:ℚ) := by exact_mod_cast hlen z hz
    dsimp [lo]
    apply (div_lt_iff₀ hL).2
    have H : dy z - 1 < len z := by have := (hdy z hz).2; omega
    simp only [one_mul]
    exact_mod_cast H
  have hhi0 : ∀ z ∈ pairs, 0 < hi z := by
    intro z hz
    have hL : (0:ℚ)<(len z:ℚ) := by exact_mod_cast hlen z hz
    dsimp [hi]
    apply div_pos _ hL
    have H : 0 < dy z + 1 := by have := (hdy z hz).1; omega
    exact_mod_cast H
  let Lset : Finset ℚ := insert 0 (pairs.image lo)
  let Uset : Finset ℚ := insert 1 (pairs.image hi)
  have hLset : Lset.Nonempty := ⟨0,by simp [Lset]⟩
  have hUset : Uset.Nonempty := ⟨1,by simp [Uset]⟩
  let l := Lset.max' hLset
  let u := Uset.min' hUset
  have hlmem : l∈Lset := Finset.max'_mem _ _
  have humem : u∈Uset := Finset.min'_mem _ _
  have hl0 : 0≤l := Finset.le_max' Lset _ (by simp [Lset])
  have hu1 : u≤1 := Finset.min'_le Uset _ (by simp [Uset])
  have hl1 : l<1 := by
    rcases Finset.mem_insert.mp hlmem with h | h
    · rw [h]; norm_num
    · obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
      rw [←he]
      exact hlo1 z hz
  have hu0 : 0<u := by
    rcases Finset.mem_insert.mp humem with h | h
    · rw [h]; norm_num
    · obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
      rw [←he]
      exact hhi0 z hz
  have hlo : ∀ z ∈ pairs, lo z ≤ l := by
    intro z hz
    exact Finset.le_max' Lset _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z,hz,rfl⟩))
  have hhi : ∀ z ∈ pairs, u ≤ hi z := by
    intro z hz
    exact Finset.min'_le Uset _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z,hz,rfl⟩))
  by_cases hlu : l<u
  · left
    have hnr : (1:ℤ)≤(n:ℤ) := by exact_mod_cast hn
    have hreprL : ∃ a b : ℤ, 0<b ∧ b≤2*(n:ℤ) ∧ l=(a:ℚ)/(b:ℚ) := by
      rcases Finset.mem_insert.mp hlmem with hh|hh
      · exact ⟨0,1,by omega,by omega,by rw [hh]; norm_num⟩
      · obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hh
        exact ⟨dy z-1,len z,hlen z hz,hlen' z hz,he.symm⟩
    have hreprU : ∃ c d : ℤ, 0<d ∧ d≤2*(n:ℤ) ∧ u=(c:ℚ)/(d:ℚ) := by
      rcases Finset.mem_insert.mp humem with hh|hh
      · exact ⟨1,1,by omega,by omega,by rw [hh]; norm_num⟩
      · obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hh
        exact ⟨dy z+1,len z,hlen z hz,hlen' z hz,he.symm⟩
    obtain ⟨a,b,hb,hbn,ha⟩ := hreprL
    obtain ⟨c,d,hd,hdn,hc⟩ := hreprU
    have hbq : (0:ℚ)<(b:ℚ) := by exact_mod_cast hb
    have hdq : (0:ℚ)<(d:ℚ) := by exact_mod_cast hd
    have ha0 : 0≤a := by
      rw [ha] at hl0
      have H := (le_div_iff₀ hbq).1 hl0
      simp only [zero_mul] at H
      exact_mod_cast H
    have ha1 : a≤b := by
      rw [ha] at hl1
      have H := (div_lt_iff₀ hbq).1 hl1
      simp only [one_mul] at H
      exact_mod_cast H.le
    have hc0 : 0≤c := by
      rw [hc] at hu0
      have H := (lt_div_iff₀ hdq).1 hu0
      simp only [zero_mul] at H
      exact_mod_cast H.le
    have hc1 : c≤d := by
      rw [hc] at hu1
      have H := (div_le_iff₀ hdq).1 hu1
      simp only [one_mul] at H
      exact_mod_cast H
    have hcross : a*d<c*b := (rat_cross_lt hb hd).1 (by simpa [ha,hc] using hlu)
    have hm := mediant_cross hcross
    have hunit := mediant_in_unit hb hd ha0 ha1 hc0 hc1 hcross
    have hden : 0<b+d := by omega
    have hlm : l < ((a+c:ℤ):ℚ)/((b+d:ℤ):ℚ) := by
      rw [ha]
      exact (rat_cross_lt hb hden).2 hm.1
    have hmu : ((a+c:ℤ):ℚ)/((b+d:ℤ):ℚ) < u := by
      rw [hc]
      exact (rat_cross_lt hden hd).2 hm.2
    have hpair : ∀ z∈pairs,
        -(b+d) < (a+c)*(x z.2-x z.1)-(b+d-(a+c))*(y z.2-y z.1) ∧
        (a+c)*(x z.2-x z.1)-(b+d-(a+c))*(y z.2-y z.1) < b+d := by
      intro z hz
      have hlow := (rat_cross_lt (hlen z hz) hden).1 (lt_of_le_of_lt (hlo z hz) hlm)
      have hhigh := (rat_cross_lt hden (hlen z hz)).1 (lt_of_lt_of_le hmu (hhi z hz))
      dsimp [dy,len] at hlow hhigh
      constructor <;> nlinarith
    refine ⟨a+c, -(b+d-(a+c)), hunit.1, by omega, by omega, ?_⟩
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · have H := hpair (i,j) ((hpairs _).2 h)
      dsimp at H
      nlinarith [H.1]
    · subst j
      simp
      omega
    · have H := hpair (j,i) ((hpairs _).2 h)
      dsimp at H
      nlinarith [H.2]
  · right
    have hul : u≤l := le_of_not_gt hlu
    have hlpos : 0<l := lt_of_lt_of_le hu0 hul
    have hult : u<1 := lt_of_le_of_lt hul hl1
    obtain ⟨zp,hzp,heL⟩ : ∃ z∈pairs, lo z=l := by
      rcases Finset.mem_insert.mp hlmem with h|h
      · rw [h] at hlpos; linarith
      · exact Finset.mem_image.mp h
    obtain ⟨zq,hzq,heU⟩ : ∃ z∈pairs, hi z=u := by
      rcases Finset.mem_insert.mp humem with h|h
      · rw [h] at hult; linarith
      · exact Finset.mem_image.mp h
    let f (i : ι) : ℚ := l*((x i+y i:ℤ):ℚ)-(y i:ℚ)
    have hfall : 1≤f zp.1-f zp.2 := by
      have hL : (0:ℚ)<(len zp:ℚ) := by exact_mod_cast hlen zp hzp
      have H : l ≤ ((dy zp-1:ℤ):ℚ)/(len zp:ℚ) := le_of_eq heL.symm
      have hh := (le_div_iff₀ hL).1 H
      dsimp [f,dy,len] at hh ⊢
      push_cast at hh ⊢
      nlinarith
    have hrise : 1≤f zq.2-f zq.1 := by
      have hL : (0:ℚ)<(len zq:ℚ) := by exact_mod_cast hlen zq hzq
      have H : ((dy zq+1:ℤ):ℚ)/(len zq:ℚ) ≤ l := by
        change hi zq ≤ l
        rw [heU]
        exact hul
      have hh := (div_le_iff₀ hL).1 H
      dsimp [f,dy,len] at hh ⊢
      push_cast at hh ⊢
      nlinarith
    obtain ⟨i,j,k,hij,hjk,H⟩ := rise_and_fall_turn f ((hpairs _).1 hzq) ((hpairs _).1 hzp) hrise hfall
    refine ⟨i,j,k,hij,hjk, monotone_turn_det
      (u := l) (hmono _ _ hij).2.2.le (hmono _ _ hjk).2.2.le ?_⟩
    dsimp [f] at H
    rcases H with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · left; constructor <;> push_cast at h1 h2 ⊢ <;> nlinarith
    · right; constructor <;> push_cast at h1 h2 ⊢ <;> nlinarith

end ChessboardHelper
#print axioms ChessboardHelper.finite_monotone_cuts
