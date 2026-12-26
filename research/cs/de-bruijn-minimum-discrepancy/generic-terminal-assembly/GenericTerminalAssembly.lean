import Mathlib.Tactic
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Lean

namespace BinaryJoin
open Equiv Equiv.Perm
variable {A:Type} [Fintype A] [DecidableEq A]

def ReachOn (p:Perm A) (S:Finset A) : Prop :=
  ∀ P:A→Prop, (∀ x∈S, P x → P (p x)) → ∀ x∈S, ∀ y∈S, P x → P y

theorem cycle_reach {p:Perm A} {S:Finset A} (h:p.IsCycleOn (↑S:Set A)) : ReachOn p S := by
  intro P st x hx y hy hp
  obtain ⟨n,hn,H⟩:=h.exists_pow_eq hx hy
  rw [←H]
  have Hmem : ∀ n:Nat, (p^n) x∈S := by
    intro n
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ',mul_apply]
      exact h.1.mapsTo ih
  clear H hn
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',mul_apply]
    exact st _ (Hmem n) ih

theorem reach_cycle {p:Perm A} {S:Finset A}
    (h:p.IsCycleOn (↑S:Set A) ∨ Set.BijOn p (↑S:Set A) (↑S:Set A)) (hr:ReachOn p S) :
    p.IsCycleOn (↑S:Set A) := by
  rcases h with h|h
  · exact h
  · refine ⟨h,?_⟩
    intro x hx y hy
    exact hr (p.SameCycle x) (fun _ _ H=>H.apply_right) x hx y hy SameCycle.rfl

-- Joining two disjoint cycles with a transposition at one vertex in each.
theorem join {p:Perm A} {S T:Finset A} (hS:p.IsCycleOn (↑S:Set A))
    (hT:p.IsCycleOn (↑T:Set A)) (dis:Disjoint S T) {a b:A} (ha:a∈S) (hb:b∈T) :
    (p*swap a b).IsCycleOn (↑(S∪T):Set A) := by
  have aT:a∉T := fun h=>Finset.disjoint_left.mp dis ha h
  have bS:b∉S := fun h=>Finset.disjoint_left.mp dis h hb
  have ab:a≠b := fun h=>bS (h ▸ ha)
  have pU : Set.BijOn p (↑(S∪T):Set A) (↑(S∪T):Set A) := by
    simpa using hS.1.union hT.1
  have sU : Set.BijOn (swap a b) (↑(S∪T):Set A) (↑(S∪T):Set A) :=
    bijOn_swap (by simp [ha]) (by simp [hb])
  apply reach_cycle (Or.inr (by simpa [mul_apply] using pU.comp sU))
  intro P step x hx y hy px
  simp only [mul_apply] at step
  have hEq : P a ↔ P b := by
    constructor
    · intro H
      have Hpb : P (p b) := by simpa using step a (by simp [ha]) H
      apply cycle_reach hT (fun z=>P z) (fun z hz hpz=>?_ ) (p b) (hT.1.mapsTo hb) b hb Hpb
      -- To reach b, allow a stopped predicate; assuming b is not in P, there is no exceptional point.
      by_cases e:z=b
      · subst z
        exact Hpb
      · have nzA:z≠a := fun he=>aT (he ▸ hz)
        have H:=step z (by simp [hz]) hpz
        rwa [swap_apply_of_ne_of_ne nzA e] at H
    · intro H
      have Hpa : P (p a) := by simpa using step b (by simp [hb]) H
      apply cycle_reach hS P (fun z hz hpz=>?_ ) (p a) (hS.1.mapsTo ha) a ha Hpa
      by_cases e:z=a
      · subst z; exact Hpa
      · have H := step z (by simp [hz]) hpz
        have nzB:z≠b := fun he=>bS (he ▸ hz)
        rwa [swap_apply_of_ne_of_ne e nzB] at H
  have stepS : ∀ z∈S, P z → P (p z) := by
    intro z hz hpz
    by_cases e:z=a
    · subst z
      simpa using step b (by simp [hb]) (hEq.mp hpz)
    · have nzB:z≠b := fun he=>bS (he ▸ hz)
      have H:=step z (by simp [hz]) hpz
      rwa [swap_apply_of_ne_of_ne e nzB] at H
  have stepT : ∀ z∈T, P z → P (p z) := by
    intro z hz hpz
    by_cases e:z=b
    · subst z
      simpa using step a (by simp [ha]) (hEq.mpr hpz)
    · have nzA:z≠a := fun he=>aT (he ▸ hz)
      have H:=step z (by simp [hz]) hpz
      rwa [swap_apply_of_ne_of_ne nzA e] at H
  have Pa : P a := by
    rcases Finset.mem_union.mp hx with hx|hx
    · exact cycle_reach hS P stepS x hx a ha px
    · exact hEq.mpr (cycle_reach hT P stepT x hx b hb px)
  rcases Finset.mem_union.mp hy with hy|hy
  · exact cycle_reach hS P stepS a ha y hy Pa
  · exact cycle_reach hT P stepT b hb y hy (hEq.mp Pa)

end BinaryJoin


namespace BinaryGreedy
open Equiv Equiv.Perm BinaryJoin
variable {A:Type} [Fintype A] [DecidableEq A]

noncomputable def orbit (F:Perm A) (a:A) : Finset A := by
  classical
  exact Finset.univ.filter (fun x=>F.SameCycle a x)

theorem mem_orbit (F:Perm A) (a x:A) : x∈orbit F a ↔ F.SameCycle a x := by
  classical
  simp [orbit]

theorem orbit_mem (F:Perm A) (a:A) : a∈orbit F a := (mem_orbit F a a).2 SameCycle.rfl

theorem orbit_cycle (F:Perm A) (a:A) : F.IsCycleOn (↑(orbit F a):Set A) := by
  refine ⟨F.bijOn (fun x=>?_ ),?_⟩
  · change F x∈orbit F a ↔ x∈orbit F a
    simp [mem_orbit,sameCycle_apply_right]
  · intro x hx y hy
    exact ((mem_orbit F a x).1 hx).symm.trans ((mem_orbit F a y).1 hy)

theorem orbit_disjoint {F:Perm A} {S:Finset A} (hs:∀ x,F x∈S ↔ x∈S)
    {a:A} (ha:a∉S) : Disjoint S (orbit F a) := by
  apply Finset.disjoint_left.mpr
  intro x hx hO
  have H:=cycle_reach (orbit_cycle F a) (fun z=>z∈S)
    (fun z _ hz=>(hs z).2 hz) x hO a (orbit_mem F a) hx
  exact ha H

theorem agrees_cycle {p F:Perm A} {S:Finset A}
    (h:F.IsCycleOn (↑S:Set A)) (he:∀ x∈S,p x=F x) : p.IsCycleOn (↑S:Set A) := by
  have H : Set.BijOn p (↑S:Set A) (↑S:Set A) := h.1.congr (fun x hx=> (he x hx).symm)
  apply reach_cycle (Or.inr H)
  intro P st x hx y hy px
  exact cycle_reach h P (fun z hz hzP=>by rw [←he z hz]; exact st z hz hzP) x hx y hy px

structure Data (A:Type) [Fintype A] [DecidableEq A] where
  F : Perm A
  T : Perm A
  C : A→A
  root : A
  h : A→Bool
  w : A→Int
  n : Nat
  Tinvolution : ∀ a,T (T a)=a
  Tne : ∀ a,T a≠a
  Ccycle : ∀ a,F.SameCycle a (C a)
  Ccomm : ∀ a,T (C a)=C (T a)
  Cbit : ∀ a,h (C a)=!(h a)
  Tbit : ∀ a,h (T a)=!(h a)
  inc : ∀ a, w (F a)=w a+(if h a then -1 else 1)
  flat : ∀ a, w (F (T a))=w a
  weight_bound : ∀ a,0≤w a ∧ w a≤n
  top_root : ∀ a,w a=n → F.SameCycle root a
  connected : ∀ S:Finset A, root∈S → (∀ a,F a∈S ↔ a∈S) →
    (∀ a∈S,T a∈S) → S=Finset.univ

def pot (D:Data A) (d:A→Bool) (a:A) : Int := D.w a + if d a then 1 else 0

structure Inv (D:Data A) (S:Finset A) (p:Perm A) (d:A→Bool) : Prop where
  root : D.root∈S
  stable : ∀ a,D.F a∈S ↔ a∈S
  cycle : p.IsCycleOn (↑S:Set A)
  untouched : ∀ a, a∉S ∨ D.T a∉S → p a=D.F a
  depths : ∀ a,d (D.F a)=d a
  root_zero : d D.root=false
  arc : ∀ a,p a=D.F a ∨ p a=D.F (D.T a)
  increment : ∀ a,pot D d (p a)=pot D d a+(if D.h a then -1 else 1)

theorem depth_same {D:Data A} {S:Finset A} {p:Perm A} {d:A→Bool}
    (I:Inv D S p d) {a b:A} (h:D.F.SameCycle a b) : d a=d b := by
  have hO:b∈orbit D.F a := (mem_orbit D.F a b).2 h
  exact (cycle_reach (orbit_cycle D.F a) (fun x=>d a=d x) 
    (fun x _ hx=>by rw [I.depths]; exact hx) a (orbit_mem _ _) b hO rfl)

theorem init (D:Data A) : Inv D (orbit D.F D.root) D.F (fun _=>false) where
  root:=orbit_mem _ _
  stable:=fun a=>by simp [mem_orbit,sameCycle_apply_right]
  cycle:=orbit_cycle _ _
  untouched:=fun _ _=>rfl
  depths:=fun _=>rfl
  root_zero:=rfl
  arc:=fun _=>Or.inl rfl
  increment:=fun a=>by simpa [pot] using D.inc a

theorem oriented_boundary {D:Data A} {S:Finset A} {p:Perm A} {d:A→Bool}
    (I:Inv D S p d) (hS:S≠Finset.univ) :
    ∃ a, a∈S ∧ D.T a∉S ∧ D.h a=d a := by
  have H:¬∀ a∈S,D.T a∈S := fun h=>hS (D.connected S I.root I.stable h)
  push_neg at H
  obtain ⟨a,ha,hT⟩:=H
  by_cases he:D.h a=d a
  · exact ⟨a,ha,hT,he⟩
  · have hS' : D.C a∈S :=
      cycle_reach (orbit_cycle D.F a) (fun x=>x∈S) (fun x _ hx=>(I.stable x).2 hx)
        a (orbit_mem _ _) (D.C a) ((mem_orbit _ _ _).2 (D.Ccycle a)) ha
    have hT' : D.T (D.C a)∉S := by
      rw [D.Ccomm]
      intro hc
      apply hT
      exact cycle_reach (orbit_cycle D.F (D.T a)) (fun x=>x∈S)
        (fun x _ hx=>(I.stable x).2 hx) (D.C (D.T a)) ((mem_orbit _ _ _).2 (D.Ccycle _))
        (D.T a) (orbit_mem _ _) hc
    refine ⟨D.C a,hS',hT',?_⟩
    rw [←depth_same I (D.Ccycle a),D.Cbit]
    cases h:D.h a <;> cases k:d a <;> simp_all

theorem extend {D:Data A} {S:Finset A} {p:Perm A} {d:A→Bool}
    (I:Inv D S p d) (hS:S≠Finset.univ) :
    ∃ (U:Finset A) (q:Perm A) (e:A→Bool), S ⊂ U ∧ Inv D U q e := by
  classical
  obtain ⟨a,ha,hb,hbit⟩:=oriented_boundary I hS
  let b:=D.T a
  let T:=orbit D.F b
  let U:=S∪T
  let q:=p*swap a b
  let e:A→Bool:=fun x=>if x∈T then !(d a) else d x
  have hbT : b∈T:=orbit_mem _ _
  have dis : Disjoint S T:=orbit_disjoint I.stable hb
  have aT : a∉T:=fun h=>Finset.disjoint_left.mp dis ha h
  have rootT : D.root∉T:=fun h=>Finset.disjoint_left.mp dis I.root h
  have ab : a≠b:=(D.Tne a).symm
  have stableT : ∀ x,D.F x∈T ↔ x∈T:=fun x=>by simp [T,mem_orbit,sameCycle_apply_right]
  have pT : ∀ x∈T,p x=D.F x := fun x hx=>I.untouched x (Or.inl (fun h=>Finset.disjoint_left.mp dis h hx))
  have pA : p a=D.F a := I.untouched a (Or.inr hb)
  have pB : p b=D.F b := pT b hbT
  have qA : q a=D.F b := by simp [q,mul_apply,pB]
  have qB : q b=D.F a := by simp [q,mul_apply,pA]
  have qOther : ∀ x,x≠a → x≠b → q x=p x := by
    intro x h1 h2; simp [q,mul_apply,swap_apply_of_ne_of_ne h1 h2]
  have eT : ∀ x∈T,e x=!(d a) := fun x h=>if_pos h
  have eN : ∀ x∉T,e x=d x := fun x h=>if_neg h
  refine ⟨U,q,e,?_,?_⟩
  · change S ⊂ S∪T
    apply Finset.ssubset_iff_subset_ne.mpr
    exact ⟨Finset.subset_union_left,fun h=>hb (h ▸ Finset.mem_union_right S hbT)⟩
  refine ⟨by simp [U,I.root],?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    simp only [U,Finset.mem_union]
    rw [I.stable,stableT]
  · exact BinaryJoin.join I.cycle (agrees_cycle (orbit_cycle D.F b) pT) dis ha hbT
  · intro x hx
    have hxa : x≠a := by
      intro h
      subst x
      rcases hx with hx|hx
      · exact hx (Finset.mem_union_left T ha)
      · exact hx (Finset.mem_union_right S hbT)
    have hxb : x≠b := by
      intro h
      subst x
      rcases hx with hx|hx
      · exact hx (Finset.mem_union_right S hbT)
      · exact hx (by rw [show D.T b=a from D.Tinvolution a]; exact Finset.mem_union_left T ha)
    rw [qOther x hxa hxb]
    exact I.untouched x (hx.imp (fun h ha=>h (Finset.mem_union_left T ha))
      (fun h ha=>h (Finset.mem_union_left T ha)))
  · intro x
    by_cases h:x∈T
    · rw [eT _ ((stableT x).2 h),eT _ h]
    · rw [eN _ (fun h' => h ((stableT x).1 h')),eN _ h,I.depths]
  · rw [eN _ rootT,I.root_zero]
  · intro x
    by_cases hxa:x=a
    · subst x
      exact Or.inr qA
    · by_cases hxb:x=b
      · subst x
        exact Or.inr (by rw [show D.T b=a from D.Tinvolution a]; exact qB)
      · rw [qOther x hxa hxb]
        exact I.arc x
  · intro x
    by_cases hxa:x=a
    · subst x
      rw [qA,pot,pot,eT _ ((stableT b).2 hbT),eN _ aT,D.flat, hbit]
      cases h:d a <;> simp
    · by_cases hxb:x=b
      · subst x
        have hfa : D.F a∉T := fun h=>aT ((stableT a).1 h)
        have hflat : D.w (D.F a)=D.w b := by
          have H:=D.flat b
          rw [show D.T b=a from D.Tinvolution a] at H
          exact H
        rw [qB,pot,pot,eN _ hfa,eT _ hbT,I.depths,hflat,show D.h b=!(D.h a) from D.Tbit a,hbit]
        cases h:d a <;> simp
      · rw [qOther x hxa hxb]
        by_cases hx:x∈T
        · rw [pT x hx,pot,pot,eT _ ((stableT x).2 hx),eT _ hx,D.inc]
          omega
        · have hpx:p x∉T := by
            intro h
            by_cases hs:x∈S
            · exact Finset.disjoint_left.mp dis (I.cycle.1.mapsTo hs) h
            · rw [I.untouched x (Or.inl hs)] at h
              exact hx ((stableT x).1 h)
          rw [pot,pot,eN _ hpx,eN _ hx]
          exact I.increment x

theorem all (D:Data A) : ∃ p d, Inv D Finset.univ p d := by
  classical
  let C : Finset (Finset A) := Finset.univ.filter (fun S=>∃ p d, Inv D S p d)
  have hC:C.Nonempty:=⟨orbit D.F D.root,by simp [C]; exact ⟨D.F,fun _=>false,init D⟩⟩
  obtain ⟨S,hSC,hmax⟩:=Finset.exists_max_image C Finset.card hC
  have H : ∃ p d, Inv D S p d := by simpa [C] using hSC
  obtain ⟨p,d,I⟩:=H
  by_cases he:S=Finset.univ
  · exact ⟨p,d,he ▸ I⟩
  · obtain ⟨U,q,e,hsub,IU⟩:=extend I he
    have hUC:U∈C:=by simp [C]; exact ⟨q,e,IU⟩
    exact False.elim (not_lt_of_ge (hmax U hUC) (Finset.card_lt_card hsub))

theorem potential_bound {D:Data A} {p:Perm A} {d:A→Bool} (I:Inv D Finset.univ p d) :
    ∀ a, 0≤pot D d a ∧ pot D d a≤D.n := by
  intro a
  obtain ⟨lo,hi⟩:=D.weight_bound a
  by_cases h:D.w a=D.n
  · have Hd := depth_same I (D.top_root a h)
    rw [I.root_zero] at Hd
    simp [pot,Hd.symm,lo,hi]
  · cases hd:d a <;> simp [pot,hd] <;> omega

end BinaryGreedy


/-! General block-balance theorem: aligned permutation blocks imply
discrepancy at most two on every interval, of any length. -/
namespace N2Block

def occ {A : Type} [DecidableEq A] (w : Nat → A) (a : A) (s L : Nat) : Nat :=
  ((List.range L).filter fun i => w (s+i) = a).length

theorem occ_succ {A : Type} [DecidableEq A] (w : Nat → A) (a : A) (s L : Nat) :
    occ w a s (L+1) = occ w a s L + (if w (s+L) = a then 1 else 0) := by
  unfold occ
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : w (s+L) = a <;> simp [h]

theorem occ_zero {A : Type} [DecidableEq A] (w : Nat → A) (a : A) (s : Nat) :
    occ w a s 0 = 0 := rfl

theorem occ_add {A : Type} [DecidableEq A] (w : Nat → A) (a : A) (s l m : Nat) :
    occ w a s (l+m) = occ w a s l + occ w a (s+l) m := by
  induction m with
  | zero => simp [occ_zero]
  | succ m ih =>
    rw [Nat.add_succ, occ_succ, occ_succ, ih]
    rw [Nat.add_assoc s l m, Nat.add_assoc]

theorem occ_mono {A : Type} [DecidableEq A] (w : Nat → A) (a : A) (s l m : Nat)
    (h : l ≤ m) : occ w a s l ≤ occ w a s m := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [occ_add]
  omega

theorem aligned_prefix {A : Type} [DecidableEq A] (w : Nat → A) (a : A) (k : Nat)
    (h : ∀ j, occ w a (j*k) k = 1) (j : Nat) :
    occ w a 0 (j*k) = j := by
  induction j with
  | zero => simp [occ_zero]
  | succ j ih =>
    rw [Nat.succ_mul, occ_add, ih, Nat.zero_add, h j]

theorem prefix_between {A : Type} [DecidableEq A] (w : Nat → A) (a : A) (k : Nat)
    (hk : 0 < k)
    (h : ∀ j, occ w a (j*k) k = 1) (s : Nat) :
    s/k ≤ occ w a 0 s ∧ occ w a 0 s ≤ s/k + 1 := by
  have he : s = (s/k)*k + s%k := by
    have hdiv := Nat.div_add_mod s k
    rw [Nat.mul_comm] at hdiv
    omega
  have hr : s%k < k := Nat.mod_lt s hk
  have h1 : (s/k)*k ≤ s := by omega
  have h2 : s ≤ (s/k+1)*k := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h3 := occ_mono w a 0 ((s/k)*k) s h1
  have h4 := occ_mono w a 0 s ((s/k+1)*k) h2
  rw [aligned_prefix w a k h (s/k)] at h3
  rw [aligned_prefix w a k h (s/k+1)] at h4
  exact ⟨h3,h4⟩

theorem balanced_blocks {A : Type} [DecidableEq A] (w : Nat → A) (k : Nat)
    (hk : 0 < k)
    (h : ∀ a j, occ w a (j*k) k = 1) :
    ∀ s L a b, occ w a s L ≤ occ w b s L + 2 := by
  intro s L a b
  have a0 := prefix_between w a k hk (h a) s
  have a1 := prefix_between w a k hk (h a) (s+L)
  have b0 := prefix_between w b k hk (h b) s
  have b1 := prefix_between w b k hk (h b) (s+L)
  have ha := occ_add w a 0 s L
  have hb := occ_add w b 0 s L
  simp only [Nat.zero_add] at ha hb
  omega


-- Direct connection to order-two window injectivity for aligned rows.
def IsDeBruijn (n k : Nat) (w : Nat → Fin k) : Prop :=
  (∀ i, w (i + k ^ n) = w i) ∧
    ∀ i j, i < k ^ n → j < k ^ n → (∀ t < n, w (i + t) = w (j + t)) → i = j

theorem row_window_injective (k : Nat) (w : Nat → Fin k)
    (hk : 0 < k)
    (periodic : ∀ i, w (i+k^2) = w i)
    (insideNe : ∀ q r, q < k → r+1 < k →
      w (q*k+r) ≠ w (q*k+r+1))
    (insideInj : ∀ q r q' r', q < k → q' < k →
      r+1 < k → r'+1 < k →
      w (q*k+r) = w (q'*k+r') →
      w (q*k+r+1) = w (q'*k+r'+1) → q=q' ∧ r=r')
    (endEq : ∀ q, q < k →
      w (q*k+(k-1)) = w (q*k+(k-1)+1))
    (endInj : ∀ q q', q < k → q' < k →
      w (q*k+(k-1)) = w (q'*k+(k-1)) → q=q') :
    IsDeBruijn 2 k w := by
  refine ⟨periodic, ?_⟩
  intro i j hi hj H
  have hiq : i/k < k := by
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    simpa [Nat.pow_succ] using hi
  have hjq : j/k < k := by
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    simpa [Nat.pow_succ] using hj
  have hir := Nat.mod_lt i hk
  have hjr := Nat.mod_lt j hk
  have hii : i/k*k + i%k = i := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i k
  have hjj : j/k*k + j%k = j := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod j k
  have h0 := H 0 (by decide)
  have h1 := H 1 (by decide)
  simp only [Nat.add_zero] at h0
  have E0 : w (i/k*k+i%k) = w (j/k*k+j%k) := by simpa only [hii,hjj] using h0
  have E1 : w (i/k*k+i%k+1) = w (j/k*k+j%k+1) := by simpa only [hii,hjj] using h1
  by_cases hri : i%k+1 < k
  · by_cases hrj : j%k+1 < k
    · obtain ⟨a,b⟩ := insideInj (i/k) (i%k) (j/k) (j%k) hiq hjq hri hrj E0 E1
      rw [a,b] at hii
      omega
    · have HJ : j%k = k-1 := by omega
      have hn := insideNe (i/k) (i%k) hiq hri
      have he := endEq (j/k) hjq
      rw [HJ] at E0 E1
      exact False.elim (hn (E0.trans (he.trans E1.symm)))
  · have HI : i%k = k-1 := by omega
    by_cases hrj : j%k+1 < k
    · have hn := insideNe (j/k) (j%k) hjq hrj
      have he := endEq (i/k) hiq
      rw [HI] at E0 E1
      exact False.elim (hn (E0.symm.trans (he.trans E1)))
    · have HJ : j%k = k-1 := by omega
      rw [HI,HJ] at E0
      have he := endInj (i/k) (j/k) hiq hjq E0
      rw [he,HI] at hii
      rw [HJ] at hjj
      omega

theorem order_two_from_aligned_rows (k : Nat) (w : Nat → Fin k)
    (hk : 0 < k)
    (periodic : ∀ i, w (i+k^2) = w i)
    (insideNe : ∀ q r, q < k → r+1 < k →
      w (q*k+r) ≠ w (q*k+r+1))
    (insideInj : ∀ q r q' r', q < k → q' < k →
      r+1 < k → r'+1 < k →
      w (q*k+r) = w (q'*k+r') →
      w (q*k+r+1) = w (q'*k+r'+1) → q=q' ∧ r=r')
    (endEq : ∀ q, q < k →
      w (q*k+(k-1)) = w (q*k+(k-1)+1))
    (endInj : ∀ q q', q < k → q' < k →
      w (q*k+(k-1)) = w (q'*k+(k-1)) → q=q')
    (block : ∀ a j, occ w a (j*k) k = 1) :
    IsDeBruijn 2 k w ∧ ∀ s L (a b : Fin k), L ≤ k^2 →
      occ w a s L ≤ occ w b s L + 2 := by
  refine ⟨row_window_injective k w hk periodic insideNe insideInj endEq endInj, ?_⟩
  intro s L a b _
  exact balanced_blocks w k hk block s L a b


def wordOfRows {k : Nat} (R : Nat → Nat → Fin k) (i : Nat) : Fin k :=
  R ((i/k)%k) (i%k)

theorem wordOfRows_eval {k : Nat} (hk : 0 < k) (R : Nat → Nat → Fin k)
    (q r : Nat) (hr : r < k) :
    wordOfRows R (q*k+r) = R (q%k) r := by
  unfold wordOfRows
  rw [Nat.mul_comm q k, Nat.mul_add_div hk, Nat.mul_add_mod, Nat.div_eq_of_lt hr,
    Nat.mod_eq_of_lt hr, Nat.add_zero]

theorem wordOfRows_periodic {k : Nat} (hk : 0 < k) (R : Nat → Nat → Fin k) (i : Nat) :
    wordOfRows R (i+k^2) = wordOfRows R i := by
  unfold wordOfRows
  rw [show k^2 = k*k by simp [Nat.pow_succ], Nat.add_mul_div_right i k hk,
    Nat.add_mul_mod_self_right, Nat.add_mod_right]

theorem singleton_filter_of_unique {A : Type} [DecidableEq A]
    (l : List A) (r : A) (nd : l.Nodup) (hr : r ∈ l)
    (hu : ∀ x, x ∈ l → x = r) : l.length = 1 := by
  cases l with
  | nil => simp at hr
  | cons a l =>
    have ha := hu a (by simp)
    subst a
    cases l with
    | nil => rfl
    | cons b l =>
      have hb := hu b (by simp)
      subst b
      simp at nd

theorem block_of_rows {k : Nat} (hk : 0 < k) (R : Nat → Nat → Fin k)
    (hrow : ∀ q, q < k → ∀ a : Fin k, ∃ r, r < k ∧ R q r = a ∧
      ∀ s, s < k → R q s = a → s = r) :
    ∀ a j, occ (wordOfRows R) a (j*k) k = 1 := by
  intro a j
  obtain ⟨r,hr,he,hu⟩ := hrow (j%k) (Nat.mod_lt j hk) a
  unfold occ
  let l := (List.range k).filter fun i => wordOfRows R (j*k+i) = a
  change l.length = 1
  have nd : l.Nodup := List.Sublist.nodup List.filter_sublist List.nodup_range
  have hm : r ∈ l := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr hr, by simp [wordOfRows_eval hk R j r hr, he]⟩
  apply singleton_filter_of_unique l r nd hm
  intro x hx
  obtain ⟨hx,hx'⟩ := List.mem_filter.mp hx
  have hxk := List.mem_range.mp hx
  have hEq : wordOfRows R (j*k+x) = a := by simpa using hx'
  rw [wordOfRows_eval hk R j x hxk] at hEq
  exact hu x hxk hEq

theorem order_two_from_cyclic_rows (k : Nat) (hk : 0 < k) (R : Nat → Nat → Fin k)
    (hrow : ∀ q, q < k → ∀ a : Fin k, ∃ r, r < k ∧ R q r = a ∧
      ∀ s, s < k → R q s = a → s = r)
    (hne : ∀ q r, q < k → r+1 < k → R q r ≠ R q (r+1))
    (hinj : ∀ q r q' r', q < k → q' < k → r+1 < k → r'+1 < k →
      R q r = R q' r' → R q (r+1) = R q' (r'+1) → q=q' ∧ r=r')
    (hjoin : ∀ q, q < k → R q (k-1) = R ((q+1)%k) 0)
    (hend : ∀ q q', q < k → q' < k → R q (k-1) = R q' (k-1) → q=q') :
    ∃ w : Nat → Fin k, IsDeBruijn 2 k w ∧ ∀ s L (a b : Fin k), L ≤ k^2 →
      occ w a s L ≤ occ w b s L + 2 := by
  refine ⟨wordOfRows R, order_two_from_aligned_rows k (wordOfRows R) hk
    (wordOfRows_periodic hk R) ?_ ?_ ?_ ?_ (block_of_rows hk R hrow)⟩
  · intro q r hq hr
    have hr0 : r < k := by omega
    rw [wordOfRows_eval hk R q r hr0, Nat.mod_eq_of_lt hq,
      Nat.add_assoc, wordOfRows_eval hk R q (r+1) hr, Nat.mod_eq_of_lt hq]
    exact hne q r hq hr
  · intro q r q' r' hq hq' hr hr' h0 h1
    have hr0 : r < k := by omega
    have hr0' : r' < k := by omega
    rw [wordOfRows_eval hk R q r hr0, wordOfRows_eval hk R q' r' hr0',
      Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq'] at h0
    rw [Nat.add_assoc, Nat.add_assoc, wordOfRows_eval hk R q (r+1) hr,
      wordOfRows_eval hk R q' (r'+1) hr', Nat.mod_eq_of_lt hq,
      Nat.mod_eq_of_lt hq'] at h1
    exact hinj q r q' r' hq hq' hr hr' h0 h1
  · intro q hq
    have hr : k-1 < k := by omega
    rw [wordOfRows_eval hk R q (k-1) hr, Nat.mod_eq_of_lt hq]
    have H : q*k+(k-1)+1 = (q+1)*k+0 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_zero]; omega
    rw [H, wordOfRows_eval hk R (q+1) 0 hk]
    exact hjoin q hq
  · intro q q' hq hq' H
    have hr : k-1 < k := by omega
    rw [wordOfRows_eval hk R q (k-1) hr, wordOfRows_eval hk R q' (k-1) hr,
      Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq'] at H
    exact hend q q' hq hq' H

end N2Block


namespace ReservoirTransfer

variable {A : Type*} [DecidableEq A]
def token (a : A) : A → Int := fun x => if x = a then 1 else 0

/-- Updating a window and its reservoir depends on the emitted head but
    not on the newly appended letter. -/
theorem step (next : A → A) (head append : A)
    (h h' z z' : A → Int)
    (hw : ∀ a, h' a = h a - token head a + token append a)
    (hz : ∀ a, z' a = z a + token (next head) a - token append a) :
    ∀ a, h' a + z' a = h a + z a + token (next head) a - token head a := by
  intro a
  rw [hw, hz]
  ring

/-- The window pairs at two switchable edges (same tails) remain valid
    under the swapped successors when their buffers differ by the
    indicated one-token transfer. -/
theorem swap (next : A → A) (a b : A) (za zb : A → Int)
    (h : ∀ x, zb x = za x + token (next a) x - token (next b) x) :
    (∀ x, zb x = za x + token (next a) x - token (next b) x) ∧
    (∀ x, za x = zb x + token (next b) x - token (next a) x) := by
  refine ⟨h, ?_⟩
  intro x
  rw [h]
  ring

/-- The transfer condition is independent of the original append letters.
    Hence the same endpoint can be reused in a later join of distinct
    cycles: its buffer and head never change. -/
theorem arbitrary_swap (next : A → A) (a b c d : A)
    (za zb zc zd : A → Int)
    (hc : ∀ x, zc x = za x + token (next a) x - token c x)
    (hd : ∀ x, zd x = zb x + token (next b) x - token d x)
    (h : ∀ x, zb x = za x + token (next a) x - token (next b) x) :
    (∀ x, zd x = za x + token (next a) x - token d x) ∧
    (∀ x, zc x = zb x + token (next b) x - token c x) := by
  constructor
  · intro x
    rw [hd, h]
    ring
  · intro x
    rw [hc, h]
    ring

variable [Fintype A]

/-- For the one-per-letter buffer, every nonpure window admits a
    constant-buffer placement: singleton counts use [0,n], and every
    larger interval uses the trivial interval [size,size+n]. -/
theorem uniform_nonpure (h : A → Nat) (n : Nat)
    (total : ∑ a, h a = n) (nonpure : ∀ a, h a < n)
    (I : Finset A) :
    (I.card = 1 → (∑ a ∈ I, (h a + 1)) ≤ n) ∧
      I.card ≤ (∑ a ∈ I, (h a + 1)) ∧
      (∑ a ∈ I, (h a + 1)) ≤ I.card + n := by
  have hsum : ∑ a ∈ I, h a ≤ n := by
    rw [←total]
    exact Finset.sum_le_sum_of_subset I.subset_univ
  have hone : (∑ _a ∈ I, (1 : Nat)) = I.card := by simp
  rw [Finset.sum_add_distrib, hone]
  refine ⟨?_, by omega, by omega⟩
  intro hcard
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  rw [ha]
  simp
  exact nonpure a

end ReservoirTransfer


namespace GenericFree

abbrev Word (m k:Nat):=Fin m→Fin (k+1)
def Missing {m k:Nat} (w:Word m k) (a:Fin (k+1)) : Prop := ∀ i,w i≠a
def Witness {m k:Nat} (w:Word m k) (a:Fin (k+1)) : Prop :=
    ∃ i j:Fin m,i<j ∧ w i=a-1 ∧ w j=a+1
def Free {m k:Nat} (w:Word m k):Prop:=∀ a,Missing w a→Witness w a

theorem missing_update {m k:Nat} {w:Word m k} {p q:Fin m}
    (hpq:p≠q) (hv:w p=w q) (a c:Fin (k+1)) :
    Missing (Function.update w p a) c → Missing w c := by
  intro hc r hr
  by_cases E:r=p
  · subst r
    exact hc q (by rw [Function.update_of_ne hpq.symm,hv.symm,hr])
  · exact hc r (by rwa [Function.update_of_ne E])

/-- Fill a missing letter without changing any other missing-letter
    witness. If the successor of the duplicated letter is missing, fill
    it first; update the earlier of the duplicate occurrences. This
    works for any alphabet size, regardless of the number of gaps. -/
theorem fill_one {m k:Nat} {w:Word m k} (hf:Free w)
    (a0:Fin (k+1)) (ha0:Missing w a0)
    (i j:Fin m) (hij:i<j) (hv:w i=w j) :
    ∃ a,Missing w a ∧ Free (Function.update w i a) ∧
      ¬ Missing (Function.update w i a) a := by
  classical
  let b:=w i
  let a:=if Missing w (b+1) then b+1 else a0
  have ha:Missing w a:=by
    dsimp [a];split <;> assumption
  refine ⟨a,ha,?_,fun H=>H i (by simp)⟩
  intro c hc
  have ho:Missing w c:=missing_update (ne_of_lt hij) hv a c hc
  have hca:c≠a:=fun E=>hc i (by simp [E])
  have H:c≠b+1:=by
    intro E;subst c
    apply hca
    simp [a,ho]
  obtain ⟨x,y,hxy,hx,hy⟩:=hf c ho
  have hxi:x≠i:=by
    intro E;subst x
    apply H
    change c=w i+1
    rw [hx,sub_add_cancel]
  by_cases hyi:y=i
  · subst y
    exact ⟨x,j,lt_trans hxy hij,by rwa [Function.update_of_ne hxi],
      by rw [Function.update_of_ne (ne_of_gt hij),←hv,hy]⟩
  · exact ⟨x,y,hxy,by rwa [Function.update_of_ne hxi],by rwa [Function.update_of_ne hyi]⟩

theorem duplicate_of_missing {m k:Nat} (hm:k+1≤m) {w:Word m k} {a:Fin (k+1)}
    (ha:Missing w a):∃ i j,i<j∧w i=w j:=by
  classical
  by_contra! H
  have inj:Function.Injective w:=by
    intro i j E
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · exact H i j h E
    · exact H j i h E.symm
  have C:(Finset.univ.image w).card=m:=by rw [Finset.card_image_of_injective _ inj];simp
  have sub:Finset.univ.image w ⊂ (Finset.univ:Finset (Fin (k+1))) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,?_⟩
    intro E
    have M:a∈Finset.univ.image w:=by rw [E];simp
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp M
    exact ha i hi
  have K:=Finset.card_lt_card sub
  simp [C] at K
  omega

inductive Walk {m k:Nat} : Word m k→Word m k→Prop where
  | refl (s):Walk s s
  | step {s t} (H:Walk s t) (p:Fin m) (a:Fin (k+1))
      (ht:Free (Function.update t p a)):Walk s (Function.update t p a)

/-- Every free word on any cyclic alphabet, at least as long as the
    alphabet size, can be made surjective by single-coordinate edits
    that remain free. -/
theorem free_to_surj {m k:Nat} (hm:k+1≤m) {w:Word m k} (hf:Free w) :
    ∃ v,Function.Surjective v ∧ Walk w v := by
  classical
  induction M:k+1-(Finset.univ.image w).card using Nat.strong_induction_on generalizing w with
  | h M ih =>
    by_cases H:Function.Surjective w
    · exact ⟨w,H,Walk.refl w⟩
    · obtain ⟨a,ha⟩:∃ a,Missing w a:=by simpa [Function.Surjective,Missing,not_forall,not_exists] using H
      obtain ⟨i,j,hij,hv⟩:=duplicate_of_missing hm ha
      obtain ⟨b,hb,hf',hnew⟩:=fill_one hf a ha i j hij hv
      let u:=Function.update w i b
      have sub:Finset.univ.image w ⊂ Finset.univ.image u:=by
        apply Finset.ssubset_iff_subset_ne.mpr
        constructor
        · intro c hc
          obtain ⟨p,_,hp⟩:=Finset.mem_image.mp hc
          apply Finset.mem_image.mpr
          by_cases E:p=i
          · subst p
            exact ⟨j,Finset.mem_univ j,by rw [show u j=Function.update w i b j from rfl,Function.update_of_ne (ne_of_gt hij),←hv,hp]⟩
          · exact ⟨p,Finset.mem_univ p,by rwa [show u p=Function.update w i b p from rfl,Function.update_of_ne E]⟩
        · intro E
          have hb':b∈Finset.univ.image u:=Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by simp [u]⟩
          rw [←E] at hb'
          obtain ⟨p,_,hp⟩:=Finset.mem_image.mp hb'
          exact hb p hp
      have C:=Finset.card_lt_card sub
      have C2:(Finset.univ.image u).card≤k+1:=by
        simpa using Finset.card_le_card (Finset.subset_univ (Finset.univ.image u))
      obtain ⟨v,hv,R⟩:=ih (k+1-(Finset.univ.image u).card) (by omega) hf' rfl
      -- concatenate the initial safe edit and the inductive walk
      have start:Walk w u:=Walk.step (Walk.refl w) i b hf'
      have trans {s t z:Word m k}(A:Walk s t)(B:Walk t z):Walk s z:=by
        induction B with
        | refl=>exact A
        | step H p a ht ih=>exact Walk.step ih p a ht
      exact ⟨v,hv,trans start R⟩
end GenericFree

namespace GenericSurj
open GenericFree

theorem free_of_surj {m k:Nat} {w:Fin m→Fin (k+1)} (h:Function.Surjective w) : Free w := by
  intro a ha
  obtain ⟨i,hi⟩:=h a
  exact False.elim (ha i hi)

theorem update_surj {m k:Nat} {w:Fin m→Fin (k+1)} (hw:Function.Surjective w)
    {p q:Fin m} (hpq:p≠q) (hv:w p=w q) (a:Fin (k+1)) :
    Function.Surjective (Function.update w p a) := by
  intro b
  obtain ⟨i,hi⟩:=hw b
  by_cases E:i=p
  · subst i
    exact ⟨q,by rwa [Function.update_of_ne hpq.symm,←hv]⟩
  · exact ⟨i,by rwa [Function.update_of_ne E]⟩

theorem duplicate {m k:Nat} (hm:k+1<m) (w:Fin m→Fin (k+1)) :
    ∃ i j, i≠j ∧ w i=w j := by
  by_contra! H
  have I:Function.Injective w:=by intro i j E;by_contra hn;exact H i j hn E
  have C:=Fintype.card_le_of_injective w I
  simp at C
  omega

theorem walk_trans {m k:Nat} {s t u:Fin m→Fin (k+1)}
    (A:Walk s t) (B:Walk t u) : Walk s u := by
  induction B with
  | refl => exact A
  | step _ p a h ih => exact Walk.step ih p a h

theorem walk_free {m k:Nat} {s t:Fin m→Fin (k+1)} (hs:Free s) (A:Walk s t) : Free t := by
  cases A with
  | refl => exact hs
  | step H p a ht => exact ht

theorem walk_symm {m k:Nat} {s t:Fin m→Fin (k+1)} (hs:Free s) (A:Walk s t) : Walk t s := by
  induction A with
  | refl => exact Walk.refl _
  | @step t H p a ht ih =>
    have ht0 := walk_free hs H
    have E:Function.update (Function.update t p a) p (t p)=t := by
      funext i; by_cases J:i=p <;> simp [J]
    have R:Walk (Function.update t p a) t := by
      have K:=Walk.step (Walk.refl (Function.update t p a)) p (t p) (E.symm ▸ ht0)
      rwa [E] at K
    exact walk_trans R ih

/-- Swapping coordinates of a surjective word needs at most four
    single-coordinate edits, all preserving surjectivity. -/
theorem swap_walk {m k:Nat} (hm:k+1<m) (w:Fin m→Fin (k+1)) (hw:Function.Surjective w)
    (i j:Fin m) : Walk w (w ∘ Equiv.swap i j) := by
  classical
  by_cases hij:i=j
  · subst j;simpa using Walk.refl w
  by_cases hab:w i=w j
  · have E:w∘Equiv.swap i j=w := by
      funext p;by_cases A:p=i
      · subst p;simp [hab]
      · by_cases B:p=j
        · subst p;simp [hab]
        · simp [Equiv.swap_apply_of_ne_of_ne A B]
    rw [E];exact Walk.refl w
  have aux (s:Fin m→Fin (k+1)) (hs:Function.Surjective s) (r:Fin m)
      (hri:r≠i) (hrj:r≠j) (hr:s i=s r) : Walk s (s∘Equiv.swap i j) := by
    let u:=Function.update s i (s j)
    have hu:=update_surj hs hri.symm hr (s j)
    let v:=Function.update u j (s i)
    have hji:u j=u i := by simp [u,(Ne.symm hij)]
    have hv:=update_surj hu (Ne.symm hij) hji (s i)
    have E:v=s∘Equiv.swap i j := by
      funext p;by_cases A:p=i
      · subst p;simp [v,u,hij]
      · by_cases B:p=j
        · subst p;simp [v,u,hij]
        · simp [v,u,A,B,Equiv.swap_apply_of_ne_of_ne A B]
    rw [←E]
    exact Walk.step (Walk.step (Walk.refl s) i (s j) (free_of_surj hu)) j (s i) (free_of_surj hv)
  by_cases hi:∃ r, r≠i ∧ w r=w i
  · obtain ⟨r,hri,hr⟩:=hi
    have hrj:r≠j:=by intro E;subst r;exact hab hr.symm
    exact aux w hw r hri hrj hr.symm
  by_cases hj:∃ r, r≠j ∧ w r=w j
  · obtain ⟨r,hrj,hr⟩:=hj
    -- The same two-step swap in reverse coordinate order.
    have hri:r≠i:=by intro E;subst r;exact hab hr
    let u:=Function.update w j (w i)
    have hu:=update_surj hw hrj.symm hr.symm (w i)
    have hji:u i=u j:=by simp [u,hij]
    let v:=Function.update u i (w j)
    have hv:=update_surj hu hij hji (w j)
    have E:v=w∘Equiv.swap i j := by
      funext p;by_cases A:p=i
      · subst p;simp [v,u,hij]
      · by_cases B:p=j
        · subst p;simp [v,u,(Ne.symm hij)]
        · simp [v,u,A,B,Equiv.swap_apply_of_ne_of_ne A B]
    rw [←E]
    exact Walk.step (Walk.step (Walk.refl w) j (w i) (free_of_surj hu)) i (w j) (free_of_surj hv)
  -- Borrow one copy of a third letter, then restore it after the swap.
  obtain ⟨r,q,hrq,hrv⟩:=duplicate hm w
  have hri:r≠i:=by intro E;subst r;exact hi ⟨q,hrq.symm,hrv.symm⟩
  have hrj:r≠j:=by intro E;subst r;exact hj ⟨q,hrq.symm,hrv.symm⟩
  have hqi:q≠i:=by intro E;subst q;exact hi ⟨r,hrq,hrv⟩
  have hqj:q≠j:=by intro E;subst q;exact hj ⟨r,hrq,hrv⟩
  let u:=Function.update w r (w i)
  have hu:=update_surj hw hrq hrv (w i)
  have hru:u i=u r:=by simp [u,hri.symm]
  have R:=aux u hu r hri hrj hru
  let v:=u∘Equiv.swap i j
  have hv:Function.Surjective v:=hu.comp (Equiv.swap i j).surjective
  have hvi:v r=v j:=by simp [v,u,Equiv.swap_apply_of_ne_of_ne hri hrj,hri.symm]
  have hz:=update_surj hv hrj hvi (w r)
  have E:Function.update v r (w r)=w∘Equiv.swap i j := by
    funext p
    by_cases A:p=r
    · subst p;simp [Equiv.swap_apply_of_ne_of_ne hri hrj]
    · by_cases B:p=i
      · subst p;simp [v,u,hri.symm,hrj.symm]
      · by_cases C:p=j
        · subst p;simp [v,u,hri.symm,hrj.symm]
        · simp [v,u,A,B,C,Equiv.swap_apply_of_ne_of_ne B C]
  have R0:Walk w u:=Walk.step (Walk.refl w) r (w i) (free_of_surj hu)
  have R1:Walk w v:=walk_trans R0 R
  have R2:=Walk.step R1 r (w r) (free_of_surj hz)
  rwa [E] at R2

def canonical {m k:Nat} (i:Fin m) : Fin (k+1) :=
  if h:i.val<k+1 then ⟨i.val,h⟩ else 0

theorem canonical_surj {m k:Nat} (hm:k+1≤m) : Function.Surjective (@canonical m k) := by
  intro a
  refine ⟨⟨a.val,by have := a.isLt;omega⟩,?_⟩
  unfold canonical
  rw [dif_pos a.isLt]

theorem prefix_surj {m k:Nat} (hm:k+1≤m) {w:Fin m→Fin (k+1)}
    (H:∀ i,i.val<k+1→w i=canonical i) : Function.Surjective w := by
  intro a
  let i:Fin m:=⟨a.val,by have := a.isLt;omega⟩
  refine ⟨i,?_⟩
  rw [H i a.isLt]
  unfold canonical;rw [dif_pos a.isLt]

/-- For m>5, all surjective five-letter words lie in one component
    of the single-coordinate-edit graph. -/
theorem surj_to_canonical {m k:Nat} (hm:k+1<m) (w:Fin m→Fin (k+1))
    (hw:Function.Surjective w) : Walk w (@canonical m k) := by
  have Hprefix (t:Nat) (ht:t≤k+1) :
      ∃ u,Function.Surjective u ∧ Walk w u ∧ ∀ i,i.val<t→u i=canonical i := by
    induction t with
    | zero => exact ⟨w,hw,Walk.refl w,fun i hi=>by omega⟩
    | succ t ih =>
      obtain ⟨u,hu,R,P⟩:=ih (by omega)
      let i:Fin m:=⟨t,by omega⟩
      obtain ⟨j,hj⟩:=hu (canonical i)
      have hJ : t≤j.val := by
        by_contra! H
        have E:=P j H
        have E':canonical j=canonical i:=E.symm.trans hj
        unfold canonical at E'
        rw [dif_pos (by omega),dif_pos (show i.val<k+1 by change t<k+1;omega)] at E'
        have V:=congrArg Fin.val E'
        change j.val=t at V
        omega
      let v:=u∘Equiv.swap i j
      refine ⟨v,hu.comp (Equiv.swap i j).surjective,walk_trans R (swap_walk hm u hu i j),?_⟩
      intro p hp
      by_cases hpt:p.val=t
      · have E:p=i:=Fin.ext hpt
        subst p
        simp [v,hj]
      · have hp':p.val<t:=by omega
        have Hpi:p≠i:=fun E=>hpt (congrArg Fin.val E)
        have Hpj:p≠j:=fun E=>by have :=congrArg Fin.val E;omega
        simp [v,Equiv.swap_apply_of_ne_of_ne Hpi Hpj,P p hp']
  obtain ⟨u,hu,R,P⟩:=Hprefix (k+1) le_rfl
  have Hcomplete (t:Nat) (ht:t≤m-(k+1)) :
      ∃ v,Walk u v ∧ ∀ i,i.val<k+1+t→v i=canonical i := by
    induction t with
    | zero => exact ⟨u,Walk.refl u,by simpa using P⟩
    | succ t ih =>
      obtain ⟨v,Rv,Pv⟩:=ih (by omega)
      let i:Fin m:=⟨k+1+t,by omega⟩
      let z:=Function.update v i (canonical i)
      have hz:Function.Surjective z:=prefix_surj (by omega) (fun j hj=>by
        have H:j≠i:=fun E=>by have V:=congrArg Fin.val E; change j.val=k+1+t at V;omega
        rw [show z j=Function.update v i (canonical i) j from rfl,Function.update_of_ne H,Pv j (by omega)])
      refine ⟨z,Walk.step Rv i (canonical i) (free_of_surj hz),?_⟩
      intro p hp
      by_cases E:p=i
      · subst p;simp [z]
      · have Hv:p.val<k+1+t:=by
          have Hp:p.val≠k+1+t:=fun V=>E (Fin.ext V)
          omega
        simp [z,E,Pv p Hv]
  obtain ⟨v,Rv,Pv⟩:=Hcomplete (m-(k+1)) le_rfl
  have E:v=canonical:=by funext i;exact Pv i (by have :=i.isLt;omega)
  rw [←E]
  exact walk_trans R Rv

theorem free_connected {m k:Nat} (hm:k+1<m) {s t:Fin m→Fin (k+1)}
    (hs:Free s) (ht:Free t) : Walk s t := by
  obtain ⟨u,hu,Ru⟩:=free_to_surj (by omega) hs
  obtain ⟨v,hv,Rv⟩:=free_to_surj (by omega) ht
  have A:=walk_trans Ru (surj_to_canonical hm u hu)
  have B:=walk_trans Rv (surj_to_canonical hm v hv)
  exact walk_trans A (walk_symm ht B)
end GenericSurj

namespace GenericForcedPhase
open GenericFree

/-- Before cyclically cutting at r, increment the old prefix.
    Rotation itself does not affect which letters are absent. -/
def shifted {m k:Nat} (w:Word m k) (r:Nat) (i:Fin m):Fin (k+1):=
    if i.val<r then w i+1 else w i

def MissPair {m k:Nat} (w:Word m k) (r:Nat) (a:Fin (k+1)):Prop :=
    ∀ i,shifted w r i≠a ∧ shifted w r i≠a+1

theorem miss_iff {m k:Nat} (w:Word m k) (r:Nat) (a:Fin (k+1)):
    MissPair w r a ↔ Missing w a ∧
      (∀ i:Fin m,i.val<r→w i≠a-1) ∧
      (∀ i:Fin m,r ≤ i.val→w i≠a+1) := by
  constructor
  · intro H
    refine ⟨?_,?_,?_⟩
    · intro i E
      by_cases hi:i.val<r
      · exact (H i).2 (by simp [shifted,hi,E])
      · exact (H i).1 (by simp [shifted,hi,E])
    · intro i hi E
      exact (H i).1 (by simp [shifted,hi,E])
    · intro i hi E
      exact (H i).2 (by simp [shifted,show ¬i.val<r by omega,E])
  · rintro ⟨ha,hp,hs⟩ i
    by_cases hi:i.val<r
    · rw [shifted,if_pos hi]
      constructor
      · intro E
        exact hp i hi (by rw [←E];simp)
      · intro E
        exact ha i (add_right_cancel E)
    · rw [shifted,if_neg hi]
      exact ⟨ha i,hs i (by omega)⟩

theorem neighbors_ne {k:Nat} (hk:2≤k) (a:Fin (k+1)):a-1≠a+1:=by
  intro H
  have E:=congrArg (fun x:Fin (k+1)=>x-a+1) H
  rw [show a-1-a+1=0 by abel,show a+1-a+1=1+1 by abel] at E
  have h1:(1:Fin (k+1)).val=1:=by
    cases k with
    | zero=>omega
    | succ k=>exact Fin.val_one k
  have V:=congrArg (fun x:Fin (k+1)=>x.val) E
  rw [Fin.val_zero,Fin.val_add,h1,Nat.mod_eq_of_lt (show 1+1<k+1 by omega)] at V
  omega

/-- Exact forced/free characterization for any alphabet size at least
    three. No enumeration of all register phases is necessary. -/
theorem forced_iff {m k:Nat} (hk:2≤k) (w:Word m k):
    (∃ r≤m,∃ a,MissPair w r a) ↔ ¬ Free w := by
  classical
  constructor
  · rintro ⟨r,hr,a,H⟩ hf
    obtain ⟨ha,hp,hs⟩:=(miss_iff w r a).mp H
    obtain ⟨x,y,hxy,hx,hy⟩:=hf a ha
    have Hx:r≤x.val:=by by_contra! hx';exact hp x hx' hx
    exact hs y (by have :=hxy;omega) hy
  · intro H
    obtain ⟨a,ha,hn⟩:∃ a,Missing w a∧¬Witness w a:=by
      by_contra h
      apply H
      intro a ha
      by_contra hn
      exact h ⟨a,ha,hn⟩
    let A:Finset (Fin m):=Finset.univ.filter (fun i=>w i=a-1)
    by_cases E:A.Nonempty
    · let j:=A.min' E
      have hj:w j=a-1:=(Finset.mem_filter.mp (Finset.min'_mem A E)).2
      refine ⟨j.val,j.isLt.le,a,(miss_iff w j.val a).mpr ⟨ha,?_,?_⟩⟩
      · intro i hi hx
        have M:i∈A:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
        have :=Finset.min'_le A i M
        change j ≤ i at this
        omega
      · intro i hi hy
        by_cases E':i=j
        · subst i;exact neighbors_ne hk a (hj.symm.trans hy)
        · have B:j < i:=by
            change j ≤ i at hi
            exact lt_of_le_of_ne hi (Ne.symm E')
          exact hn ⟨j,i,B,hj,hy⟩
    · refine ⟨m,le_rfl,a,(miss_iff w m a).mpr ⟨ha,?_,?_⟩⟩
      · intro i hi hx
        exact E ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
      · intro i hi;exact False.elim (by have :=i.isLt;omega)
end GenericForcedPhase

namespace GenericRegister
open Equiv Equiv.Perm

abbrev State (n k:Nat):=Fin (n+1)→Fin (k+1)
def head {n k:Nat} (s:State n k):=s 0
def append {n k:Nat} (s:State n k) (b:Fin (k+1)):State n k :=
  Fin.snoc (fun i:Fin n=>s i.succ) b

def F (n k:Nat):Perm (State n k) where
  toFun s:=append s (head s+1)
  invFun s:=Fin.cons (s (Fin.last n)-1) (fun i:Fin n=>s i.castSucc)
  left_inv s:=by
    funext i;refine Fin.cases ?_ (fun j=>?_) i <;> simp [append,head]
  right_inv s:=by
    funext i;refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [append,head]

def translate {n k:Nat} (s:State n k) (d:Fin (k+1)):State n k:=fun i=>s i+d
@[simp] theorem F_apply {n k:Nat} (s:State n k):F n k s=append s (head s+1):=rfl

theorem append_index {n k:Nat} (s:State n k) (b:Fin (k+1)) (i:Fin (n+1)):
    append s b i=if h:i.val<n then s ⟨i.val+1,by omega⟩ else b:=by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp [append]
  · simp [append,j.isLt];rfl

theorem pow_index {n k:Nat} (s:State n k) (t:Nat) (ht:t≤n+1) (i:Fin (n+1)):
    (F n k^t) s i =
      if h:i.val+t<n+1 then s ⟨i.val+t,h⟩ else s ⟨i.val+t-(n+1),by have hi:=i.isLt;omega⟩+1 := by
  induction t generalizing i with
  | zero=>simp [i.isLt]
  | succ t ih=>
    rw [pow_succ',mul_apply,F_apply,append_index]
    split
    · rename_i h
      rw [ih (by omega)]
      simp only [Fin.val_mk]
      by_cases H:i.val+(t+1)<n+1
      · rw [dif_pos (by omega : i.val+1+t<n+1),dif_pos H]
        congr 1;apply Fin.ext;simp;omega
      · rw [dif_neg (by omega : ¬i.val+1+t<n+1),dif_neg H]
        congr 2;apply Fin.ext;simp;omega
    · rename_i h
      have hi:i.val=n:=by have H:=i.isLt;omega
      simp only [head]
      rw [ih (by omega)]
      simp [show t<n+1 by omega,show ¬i.val+(t+1)<n+1 by omega]
      congr 2;omega

theorem pow_translate {n k:Nat} (s:State n k):(F n k^(n+1)) s=translate s 1:=by
  funext i
  rw [pow_index s (n+1) (by omega)]
  simp [translate,show ¬i.val+(n+1)<n+1 by omega]

theorem pow_blocks {n k:Nat} (s:State n k) (b:Nat):
    (F n k^((n+1)*b)) s=translate s ⟨b%(k+1),Nat.mod_lt _ (by omega)⟩:=by
  induction b with
  | zero=>funext i;simp [translate]
  | succ b ih=>
    rw [Nat.mul_succ,pow_add,Equiv.Perm.mul_apply]
    rw [←Equiv.Perm.mul_apply,←pow_add,Nat.add_comm,pow_add,Equiv.Perm.mul_apply,ih,pow_translate]
    have E:(⟨(b+1)%(k+1),Nat.mod_lt _ (by omega)⟩:Fin (k+1))=⟨b%(k+1),Nat.mod_lt _ (by omega)⟩+1:=by
      apply Fin.ext;simp [Fin.val_add,Nat.mod_add_mod,Fin.val_one]
    rw [E];funext i;simp [translate,add_assoc]

theorem translate_cycle {n k:Nat} (s:State n k) (d:Fin (k+1)):
    (F n k).SameCycle s (translate s d):=by
  have E:(F n k^((n+1)*d.val)) s=translate s d:=by rw [pow_blocks];congr;exact Nat.mod_eq_of_lt d.isLt
  rw [←E];exact SameCycle.rfl.pow_right

/-- A missing adjacent pair in the shifted representation is missing
    in the corresponding actual increment-register orbit phase. -/
theorem phase_miss {n k:Nat} {s:State n k} {r:Nat} (hr:r≤n+1)
    {a:Fin (k+1)} (h:GenericForcedPhase.MissPair s r a):
    GenericFree.Missing ((F n k^r) s) a ∧
      GenericFree.Missing ((F n k^r) s) (a+1):=by
  have H:∀ i, (F n k^r) s i≠a ∧ (F n k^r) s i≠a+1:=by
    intro i
    rw [pow_index s r hr]
    split
    · rename_i hi
      simpa [GenericForcedPhase.shifted,show ¬i.val+r<r by omega] using h ⟨i.val+r,hi⟩
    · rename_i hi
      have hh:i.val+r-(n+1)<r:=by have :=i.isLt;omega
      simpa [GenericForcedPhase.shifted,hh] using h ⟨i.val+r-(n+1),by have :=i.isLt;omega⟩
  exact ⟨fun i=>(H i).1,fun i=>(H i).2⟩

/-- Every nonfree increment-register orbit has a representative avoiding
    two adjacent letters, hence after relabeling only k-1 symbols are
    needed (the full alphabet has k+1 symbols). -/
theorem forced_representative {n k:Nat} (hk:2≤k) (s:State n k)
    (hf:¬GenericFree.Free s):
    ∃ t:State n k,(F n k).SameCycle s t ∧ ∀ i,(t i).val<k-1:=by
  obtain ⟨r,hr,a,H⟩:=(GenericForcedPhase.forced_iff hk s).mpr hf
  obtain ⟨ha,hb⟩:=phase_miss hr H
  let p:Fin (k+1):=⟨k-1,by omega⟩
  let q:=p-a
  let u:=(F n k^r) s
  let t:=translate u q
  refine ⟨t,SameCycle.trans SameCycle.rfl.pow_right (translate_cycle u q),?_⟩
  intro i
  have H1:t i≠p:=by
    intro E
    exact ha i (add_right_cancel (show u i+q=a+q by rw [show u i+q=t i from rfl,E];dsimp [q];abel))
  have Hp:p+1=(⟨k,by omega⟩:Fin (k+1)):=by
    apply Fin.ext
    simp [p,Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt (show 1<k+1 by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have H2:t i≠⟨k,by omega⟩:=by
    intro E
    apply hb i
    apply add_right_cancel (b:=q)
    change u i+q=(a+1)+q
    rw [show u i+q=t i from rfl,E,←Hp]
    dsimp [q];abel
  have Hn:(t i).val≠k-1:=fun V=>H1 (Fin.ext V)
  have Hm:(t i).val≠k:=fun V=>H2 (Fin.ext V)
  have :=(t i).isLt
  omega

theorem phase_miss_reverse {n k:Nat} {s:State n k} {r:Nat} (hr:r≤n+1)
    {a:Fin (k+1)}
    (ha:GenericFree.Missing ((F n k^r) s) a)
    (hb:GenericFree.Missing ((F n k^r) s) (a+1)):
    GenericForcedPhase.MissPair s r a:=by
  intro j
  by_cases hj:j.val<r
  · let p:Fin (n+1):=⟨j.val+n+1-r,by omega⟩
    have H:(F n k^r) s p=s j+1:=by
      rw [pow_index s r hr,dif_neg (by change ¬j.val+n+1-r+r<n+1;omega)]
      have E:(⟨p.val+r-(n+1),by have :=j.isLt;change j.val+n+1-r+r-(n+1)<n+1;omega⟩:Fin (n+1))=j:=Fin.ext (by change j.val+n+1-r+r-(n+1)=j.val;omega)
      rw [E]
    rw [GenericForcedPhase.shifted,if_pos hj,←H]
    exact ⟨ha p,hb p⟩
  · let p:Fin (n+1):=⟨j.val-r,by have :=j.isLt;omega⟩
    have H:(F n k^r) s p=s j:=by
      rw [pow_index s r hr,dif_pos (by have :=j.isLt;change j.val-r+r<n+1;omega)]
      congr 1
      apply Fin.ext
      change j.val-r+r=j.val
      omega
    rw [GenericForcedPhase.shifted,if_neg hj,←H]
    exact ⟨ha p,hb p⟩

theorem phase_form {n k:Nat} (s:State n k) (e:Nat):
    ∃ r<n+1,∃ q:Fin (k+1),
      (F n k^e) s=translate ((F n k^r) s) q:=by
  let r:=e%(n+1)
  let b:=e/(n+1)
  refine ⟨r,Nat.mod_lt _ (by omega),⟨b%(k+1),Nat.mod_lt _ (by omega)⟩,?_⟩
  have E:(n+1)*b+r=e:=by dsimp [r,b];exact Nat.div_add_mod e (n+1)
  rw [←E,pow_add,Equiv.Perm.mul_apply,pow_blocks]

theorem free_no_pair {n k:Nat} (hk:2≤k) {s t:State n k} (hs:GenericFree.Free s)
    (hc:(F n k).SameCycle s t) (a:Fin (k+1)):
    ¬(GenericFree.Missing t a ∧ GenericFree.Missing t (a+1)):=by
  intro ⟨ha,hb⟩
  obtain ⟨e,he⟩:=hc.exists_nat_pow_eq
  obtain ⟨r,hr,q,H⟩:=phase_form s e
  have E:t=translate ((F n k^r) s) q:=he.symm.trans H
  have A:GenericFree.Missing ((F n k^r) s) (a-q):=by
    intro i hi
    exact ha i (by rw [E];change (F n k^r) s i+q=a;rw [hi,sub_add_cancel])
  have B:GenericFree.Missing ((F n k^r) s) (a-q+1):=by
    intro i hi
    exact hb i (by rw [E];change (F n k^r) s i+q=a+1;rw [hi];abel)
  exact ((GenericForcedPhase.forced_iff hk s).mp ⟨r,hr.le,a-q,phase_miss_reverse hr.le A B⟩) hs

theorem free_cycle {n k:Nat} (hk:2≤k) {s t:State n k} (hs:GenericFree.Free s)
    (hc:(F n k).SameCycle s t):GenericFree.Free t:=by
  by_contra hf
  obtain ⟨r,hr,a,H⟩:=(GenericForcedPhase.forced_iff hk t).mpr hf
  exact free_no_pair hk hs (hc.pow_right (n:=r)) a (phase_miss hr H)
end GenericRegister

namespace GenericReservoirStar
variable {α:Type*} [DecidableEq α]

def token (a b:α):Int:=if a=b then 1 else 0
def star (anchor depth a:α):Int:=1+token a anchor-token a depth

theorem token_sum (S:Finset α) (a:α):
    (∑ x∈S,token x a)=(if a∈S then 1 else 0) := by
  classical
  simp [token,Finset.sum_ite_eq',eq_comm]

theorem star_sum (S:Finset α) (anchor depth:α):
    (∑ x∈S,star anchor depth x)=(S.card:Int)+
      (if anchor∈S then 1 else 0)-(if depth∈S then 1 else 0):=by
  simp only [star,Finset.sum_sub_distrib,Finset.sum_add_distrib,token_sum,
    Finset.sum_const,nsmul_eq_mul,mul_one]

/-- The same single-token-transfer reservoir works on every finite
    alphabet, for any interval whose original histogram mass is at
    least one and whose complement also has mass at least one. -/
theorem interval_safe (S:Finset α) (h:α→Int) (n:Int)
    (hl:1≤∑ a∈S,h a) (hu:(∑ a∈S,h a)≤n-1) (anchor depth:α):
    (S.card:Int)≤∑ a∈S,(h a+star anchor depth a) ∧
    (∑ a∈S,(h a+star anchor depth a))≤n+S.card:=by
  rw [Finset.sum_add_distrib,star_sum]
  split <;> split <;> omega

theorem singleton_safe (h:α→Int) (n:Int) (a anchor depth:α)
    (hl:0≤h a) (hu:h a≤n-2):
    0≤h a+star anchor depth a ∧ h a+star anchor depth a≤n:=by
  unfold star token
  split <;> split <;> omega

theorem buffer_mass [Fintype α] (anchor depth:α):
    ∑ a,star anchor depth a=Fintype.card α:=by
  rw [star_sum];simp

theorem nonnegative (anchor depth a:α):0≤star anchor depth a:=by
  unfold star token
  split <;> split <;> omega
end GenericReservoirStar

namespace GenericTerminal
open Equiv Equiv.Perm Relation GenericFree GenericSurj GenericRegister GenericReservoirStar

theorem cut_edge {α:Type*} {E:α→α→Prop} {S:α→Prop} {s t:α}
    (H:ReflTransGen E s t) (hs:S s) (ht:¬S t) :
    ∃ x y,S x ∧ ¬S y ∧ E x y := by
  induction H with
  | refl => exact False.elim (ht hs)
  | @tail b c H h ih =>
    by_cases hb:S b
    · exact ⟨b,c,hb,ht,h⟩
    · exact ih hb

def Edge {m k:Nat} (s t:Word m k):Prop :=
  Free s ∧ Free t ∧ ∃ p a,t=Function.update s p a

theorem path_of_walk {m k:Nat} {s t:Word m k} (hs:Free s) (H:Walk s t):
    ReflTransGen Edge s t:=by
  induction H with
  | refl=>exact ReflTransGen.refl
  | step H p a ht ih=>exact ReflTransGen.tail ih ⟨walk_free hs H,ht,p,a,rfl⟩

/-- Once all nonfree orbits and all free neighbors of covered
    nonflexible orbits are covered, no further branching search is
    needed for the remaining free orbits, on ANY alphabet. -/
theorem terminal_extension {m k:Nat} (hm:k+1<m)
    (S Flexible:Word m k→Prop)
    (hclosed:∀ x y,S x→¬Flexible x→Edge x y→S y)
    {s t:Word m k} (hs:Free s) (ht:Free t) (hsi:S s) (hti:¬S t):
    ∃ x y,S x ∧ Flexible x ∧ ¬S y ∧ Edge x y:=by
  obtain ⟨x,y,hx,hy,he⟩:=cut_edge (path_of_walk hs (free_connected hm hs ht)) hsi hti
  refine ⟨x,y,hx,?_,hy,he⟩
  by_contra hn
  exact hy (hclosed x y hx hn he)

theorem rotate_edit {n k:Nat} (s:State n k) (i:Fin (n+1)) (a:Fin (k+1)):
    (F n k^i.val) (Function.update s i a)=
      Function.update ((F n k^i.val) s) 0 a:=by
  funext j
  rw [pow_index _ _ (by have :=i.isLt;omega)]
  by_cases H:j.val+i.val<n+1
  · rw [dif_pos H]
    by_cases J:j=0
    · subst j
      simp
    · rw [Function.update_of_ne J,pow_index _ _ (by have :=i.isLt;omega),dif_pos H]
      apply Function.update_of_ne
      intro E;apply J;apply Fin.ext
      have V:=congrArg Fin.val E
      change j.val+i.val=i.val at V
      change j.val=0
      omega
  · rw [dif_neg H]
    have J:j≠0:=by intro E;subst j;exact H (by simpa using i.isLt)
    rw [Function.update_of_ne J,pow_index _ _ (by have :=i.isLt;omega),dif_neg H]
    congr 1
    apply Function.update_of_ne
    intro E
    have V:=congrArg Fin.val E
    change j.val+i.val-(n+1)=i.val at V
    have :=j.isLt
    omega

/-- Any one-coordinate edit of a free orbit can become an actual
    equal-tail switch compatible with a chosen star reservoir, by
    rotating the edited coordinate to the head and translating h.
    The destination accepts another star reservoir. -/
theorem star_contact {n k:Nat} (s:State n k) (i:Fin (n+1))
    (a anchor depth:Fin (k+1)) :
    ∃ u v:State n k,∃ depth':Fin (k+1),
      (F n k).SameCycle s u ∧
      (F n k).SameCycle (Function.update s i a) v ∧
      (∀ j,j≠0→u j=v j) ∧
      (∀ b,star anchor depth' b=star anchor depth b+
        token b (u 0+1)-token b (v 0+1)):=by
  let x:=(F n k^i.val) s
  let y:=(F n k^i.val) (Function.update s i a)
  let q:=depth-(x 0+1)
  let u:=translate x q
  let v:=translate y q
  let depth':=v 0+1
  have hy:y=Function.update x 0 a:=rotate_edit s i a
  have E:u 0+1=depth:=by dsimp [u,translate,q];abel
  refine ⟨u,v,depth',SameCycle.trans SameCycle.rfl.pow_right (translate_cycle x q),
    SameCycle.trans SameCycle.rfl.pow_right (translate_cycle y q),?_,?_⟩
  · intro j hj
    simp [u,v,translate,hy,Function.update_of_ne hj]
  · intro b
    rw [E]
    change star anchor depth' b=star anchor depth b+token b depth-token b depth'
    unfold GenericReservoirStar.star
    abel
end GenericTerminal

namespace GenericReservoirJoin
open Equiv Equiv.Perm GenericRegister GenericReservoirStar

def Valid {n k:Nat} (p:Perm (State n k)) (z:State n k→Fin (k+1)→Int)
    (s:State n k):Prop:=
  ∃ c:Fin (k+1),p s=append s c ∧
    ∀ a,z (p s) a=z s a+token a (head s+1)-token a c

theorem append_eq {n k:Nat} {s t:State n k}
    (h:∀ i:Fin (n+1),i≠0→s i=t i) (c:Fin (k+1)):
    append s c=append t c:=by
  unfold append
  congr 1
  funext i
  exact h i.succ (Fin.succ_ne_zero i)

/-- Equal-tail successor swaps preserve the reservoir recurrence
    even after previous swaps. This generic lemma is the sound
    primitive underlying successive orbit joins. -/
theorem join_valid {n k:Nat} {p:Perm (State n k)} {z:State n k→Fin (k+1)→Int}
    {S:Finset (State n k)} {x y:State n k}
    (hx:x∈S) (hy:y∈S) (hxy:x≠y)
    (hvalid:∀ s∈S,Valid p z s)
    (htail:∀ i,i≠0→x i=y i)
    (htransfer:∀ a,z y a=z x a+token a (head x+1)-token a (head y+1)):
    ∀ s∈S,Valid (p*swap x y) z s:=by
  intro s hs
  obtain ⟨c,hc,Hc⟩:=hvalid x hx
  obtain ⟨d,hd,Hd⟩:=hvalid y hy
  by_cases Hx:s=x
  · subst s
    refine ⟨d,?_,?_⟩
    · simp [mul_apply,hd,append_eq htail d]
    · intro a
      simp only [mul_apply,swap_apply_left]
      rw [Hd a,htransfer a]
      ring
  · by_cases Hy:s=y
    · subst s
      refine ⟨c,?_,?_⟩
      · simp [mul_apply,hc,append_eq htail c]
      · intro a
        simp only [mul_apply,swap_apply_right]
        rw [Hc a,htransfer a]
        ring
    · obtain ⟨a,ha,H⟩:=hvalid s hs
      exact ⟨a,by simpa [mul_apply,swap_apply_of_ne_of_ne Hx Hy] using ha,
        by simpa [mul_apply,swap_apply_of_ne_of_ne Hx Hy] using H⟩

theorem join_cycle_valid {n k:Nat} {p:Perm (State n k)} {z:State n k→Fin (k+1)→Int}
    {S T:Finset (State n k)} {x y:State n k}
    (hS:p.IsCycleOn (S:Set (State n k))) (hT:p.IsCycleOn (T:Set (State n k)))
    (dis:Disjoint S T) (hx:x∈S) (hy:y∈T)
    (hvalid:∀ s∈S∪T,Valid p z s)
    (htail:∀ i,i≠0→x i=y i)
    (htransfer:∀ a,z y a=z x a+token a (head x+1)-token a (head y+1)):
    (p*swap x y).IsCycleOn (↑(S∪T):Set (State n k)) ∧
      ∀ s∈S∪T,Valid (p*swap x y) z s:=by
  have hxy:x≠y:=fun E=>Finset.disjoint_left.mp dis hx (E ▸ hy)
  exact ⟨BinaryJoin.join hS hT dis hx hy,
    join_valid (Finset.mem_union_left T hx) (Finset.mem_union_right S hy) hxy hvalid htail htransfer⟩
end GenericReservoirJoin

namespace GenericAssembly
open Equiv Equiv.Perm GenericRegister GenericFree GenericTerminal
  GenericReservoirStar GenericReservoirJoin BinaryGreedy
set_option maxHeartbeats 0

def Buffer (n k:Nat):=State n k→Fin (k+1)→Int
def Flexible {n k:Nat} (z:Buffer n k) (s:State n k):Prop:=
  ∃ a d:Fin (k+1),∀ t,(F n k).SameCycle s t→z t=GenericReservoirStar.star a d

theorem same_mem {A:Type} [Fintype A] [DecidableEq A] {p:Perm A}
    {S:Finset A} (hs:∀ x,p x∈S↔x∈S) {x y:A} (h:p.SameCycle x y):x∈S↔y∈S:=by
  obtain ⟨j,hj⟩:=h.exists_nat_pow_eq
  rw [←hj]
  clear hj h
  induction j with
  | zero=>simp
  | succ j ih=>rw [pow_succ',mul_apply,hs];exact ih

structure Inv {n k:Nat} (Safe:State n k→(Fin (k+1)→Int)→Prop)
    (S:Finset (State n k)) (p:Perm (State n k)) (z:Buffer n k):Prop where
  stable:∀ x,F n k x∈S↔x∈S
  cycle:p.IsCycleOn (S:Set (State n k))
  outside:∀ x,x∉S→p x=F n k x
  valid:∀ x∈S,Valid p z x
  safe:∀ x∈S,Safe x (z x)
  forced:∀ x,¬Free x→x∈S
  seed:∃ x∈S,Free x
  boundary:∀ x y,x∈S→¬Flexible z x→Edge x y→y∈S

/-- The only new colors needed are on a previously uncovered free
    register orbit. Its flexible star color is determined by one edit.
    The closed-boundary invariant persists. -/
theorem extend {n k:Nat} (hk:2≤k)
    {Safe:State n k→(Fin (k+1)→Int)→Prop}
    (hsafe:∀ s,Free s→∀ a d,Safe s (GenericReservoirStar.star a d))
    {S:Finset (State n k)} {p:Perm (State n k)} {z:Buffer n k}
    (I:Inv Safe S p z) {x y:State n k}
    (hx:x∈S) (hf:Flexible z x) (hy:y∉S) (he:Edge x y):
    ∃ U q z',S⊂U∧Inv Safe U q z':=by
  classical
  obtain ⟨fx,fy,i,a,ha⟩:=he
  obtain ⟨anchor,depth,Hdepth⟩:=hf
  obtain ⟨u,v,d',hu,hv0,htail,htransfer⟩:=star_contact x i a anchor depth
  have hv:(F n k).SameCycle y v:=ha.symm ▸ hv0
  let T:=orbit (F n k) y
  let U:=S∪T
  have dis:Disjoint S T:=orbit_disjoint I.stable hy
  have huS:u∈S:=(same_mem I.stable hu).1 hx
  have hvT:v∈T:=(mem_orbit _ _ _).2 hv
  have hvS:v∉S:=fun H=>Finset.disjoint_left.mp dis H hvT
  have huT:u∉T:=fun H=>Finset.disjoint_left.mp dis huS H
  have stableT:∀ x,F n k x∈T↔x∈T:=fun x=>by simp only [T,mem_orbit,sameCycle_apply_right]
  let z':Buffer n k:=fun s=>if s∈T then GenericReservoirStar.star anchor d' else z s
  have zT:∀ s∈T,z' s=GenericReservoirStar.star anchor d':=by intro s H;simp [z',H]
  have zS:∀ s∈S,z' s=z s:=by intro s H;simp [z',show s∉T from fun E=>Finset.disjoint_left.mp dis H E]
  have pT:∀ s∈T,p s=F n k s:=fun s H=>I.outside s (fun E=>Finset.disjoint_left.mp dis E H)
  have hV:∀ s∈U,Valid p z' s:=by
    intro s hs
    rcases Finset.mem_union.mp hs with hS|hT
    · obtain ⟨c,Hc,H⟩:=I.valid s hS
      exact ⟨c,Hc,fun b=>by rw [zS s hS,zS (p s) (I.cycle.1.mapsTo hS)];exact H b⟩
    · refine ⟨head s+1,by rw [pT s hT,F_apply],?_⟩
      intro b
      rw [pT s hT,zT s hT,zT _ ((stableT s).2 hT)]
      abel
  have htr:∀ b,z' v b=z' u b+token b (head u+1)-token b (head v+1):=by
    intro b
    rw [zS u huS,zT v hvT,Hdepth u hu]
    exact htransfer b
  obtain ⟨hcycle,hjoined⟩:=join_cycle_valid I.cycle (agrees_cycle (orbit_cycle (F n k) y) pT) dis huS hvT hV htail htr
  let q:=p*swap u v
  refine ⟨U,q,z',?_,?_⟩
  · exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,
      fun E=>hy (E ▸ Finset.mem_union_right S (orbit_mem _ _))⟩
  refine ⟨?_,hcycle,?_,hjoined,?_,?_,?_,?_⟩
  · intro s
    simp only [U,Finset.mem_union]
    rw [I.stable,stableT]
  · intro s hs
    have hsS:s∉S:=fun H=>hs (Finset.mem_union_left T H)
    have hsT:s∉T:=fun H=>hs (Finset.mem_union_right S H)
    have H1:s≠u:=fun E=>hsS (E ▸ huS)
    have H2:s≠v:=fun E=>hsT (E ▸ hvT)
    simp [q,mul_apply,swap_apply_of_ne_of_ne H1 H2,I.outside s hsS]
  · intro s hs
    rcases Finset.mem_union.mp hs with hS|hT
    · rw [zS s hS];exact I.safe s hS
    · rw [zT s hT];exact hsafe s (free_cycle hk fy ((mem_orbit _ _ _).1 hT)) anchor d'
  · intro s h;exact Finset.mem_union_left T (I.forced s h)
  · obtain ⟨s,hs,hf⟩:=I.seed
    exact ⟨s,Finset.mem_union_left T hs,hf⟩
  · intro s t hs hn hE
    have hsS:s∈S:=by
      rcases Finset.mem_union.mp hs with H|H
      · exact H
      · exact False.elim (hn ⟨anchor,d',fun w hw=>zT w ((mem_orbit _ _ _).2 (((mem_orbit _ _ _).1 H).trans hw))⟩)
    have hnot:¬Flexible z s:=by
      rintro ⟨a,d,H⟩
      apply hn
      exact ⟨a,d,fun w hw=>by rw [zS w ((same_mem I.stable hw).1 hsS),H w hw]⟩
    exact Finset.mem_union_left T (I.boundary s t hsS hnot hE)

/-- Fully general terminal-assembly reduction: after a connected safe
    terminal subsystem, an arbitrary-length/alphabet construction no
    longer requires a search over all words. -/
theorem finish {n k:Nat} (hk:2≤k) (hn:k+1<n+1)
    {Safe:State n k→(Fin (k+1)→Int)→Prop}
    (hsafe:∀ s,Free s→∀ a d,Safe s (GenericReservoirStar.star a d))
    {S0:Finset (State n k)} {p0:Perm (State n k)} {z0:Buffer n k}
    (I0:Inv Safe S0 p0 z0):
    ∃ p z,Inv Safe Finset.univ p z:=by
  classical
  let C:Finset (Finset (State n k)):=Finset.univ.filter (fun S=>∃ p z,Inv Safe S p z)
  have Cn:C.Nonempty:=⟨S0,by simp [C];exact ⟨p0,z0,I0⟩⟩
  obtain ⟨S,hs,Hmax⟩:=Finset.exists_max_image C Finset.card Cn
  obtain ⟨p,z,I⟩:∃ p z,Inv Safe S p z:=by simpa [C] using hs
  have E:S=Finset.univ:=by
    by_contra H
    obtain ⟨t,ht⟩:∃ t,t∉S:=by
      by_contra H';apply H;apply Finset.eq_univ_of_forall;simpa using H'
    have ft:Free t:=by by_contra h;exact ht (I.forced t h)
    obtain ⟨s,hs,fs⟩:=I.seed
    obtain ⟨x,y,hx,hflex,hy,he⟩:=terminal_extension hn (fun s=>s∈S) (Flexible z) I.boundary fs ft hs ht
    obtain ⟨U,q,z',hU,IU⟩:=extend hk hsafe I hx hflex hy he
    have Hm:U∈C:=by simp [C];exact ⟨q,z',IU⟩
    exact (not_lt_of_ge (Hmax U Hm)) (Finset.card_lt_card hU)
  exact ⟨p,z,E ▸ I⟩
end GenericAssembly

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

namespace GenericReservoirFinal
open Equiv Equiv.Perm GenericRegister GenericReservoirJoin GenericAssembly
  GenericReservoirSafe GenericReservoirStar N2Block
set_option maxHeartbeats 0

def root (n k:Nat):State n k:=fun _=>0

def pot {n k:Nat} (z:Buffer n k) (s:State n k) (a:Fin (k+1)):Int:=hist s a+z s a

theorem hist_append {n k:Nat} (s:State n k) (b a:Fin (k+1)):
    hist (append s b) a=hist s a-token a (head s)+token a b:=by
  unfold head hist token
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]
  simp only [append,Fin.snoc_castSucc,Fin.snoc_last]
  have H0:(if a=s 0 then (1:Int) else 0)=(if s 0=a then 1 else 0):=by
    by_cases H:a=s 0
    · simp [H]
    · simp [H,Ne.symm H]
  have Hb:(if a=b then (1:Int) else 0)=(if b=a then 1 else 0):=by
    by_cases H:a=b
    · simp [H]
    · simp [H,Ne.symm H]
  rw [H0,Hb]
  ring

theorem pot_step {n k:Nat} {p:Perm (State n k)} {z:Buffer n k} {s:State n k}
    (h:Valid p z s) (a:Fin (k+1)):
    pot z s a-pot z (p s) a=(if head s=a then 1 else 0)-(if head s+1=a then 1 else 0):=by
  obtain ⟨b,hb,H⟩:=h
  unfold pot
  rw [H a,hb,hist_append]
  unfold token
  simp only [eq_comm (a:=a)]
  ring

theorem shift {n k:Nat} {p:Perm (State n k)} {z:Buffer n k}
    (I:Inv Safe Finset.univ p z) (s:State n k) (i:Fin n):
    p s i.castSucc=s i.succ:=by
  obtain ⟨b,H,_⟩:=I.valid s (Finset.mem_univ _)
  rw [H];simp [append]

theorem iter_shift {n k:Nat} {p:Perm (State n k)} {z:Buffer n k}
    (I:Inv Safe Finset.univ p z) (s:State n k) (t:Nat) (i:Fin (n+1))
    (hi:i.val+t<n+1):(p^t) s i=s ⟨i.val+t,hi⟩:=by
  induction t generalizing i with
  | zero=>simp
  | succ t ih=>
    rw [pow_succ',mul_apply]
    have H:i.val<n:=by omega
    let j:Fin n:=⟨i.val,H⟩
    have E:j.castSucc=i:=Fin.ext rfl
    calc
      p ((p^t) s) i=p ((p^t) s) j.castSucc:=congrArg (p ((p^t) s)) E.symm
      _=(p^t) s j.succ:=shift I _ _
      _=s ⟨j.succ.val+t,by simp [j];omega⟩:=ih j.succ (by simp [j];omega)
      _=s ⟨i.val+(t+1),hi⟩:=by apply congrArg s;apply Fin.ext;simp [j];omega

noncomputable def word {n k:Nat} (p:Perm (State n k)) (i:Nat):Fin (k+1):=
  head ((p^i) (root n k))

theorem word_at {n k:Nat} {p:Perm (State n k)} {z:Buffer n k}
    (I:Inv Safe Finset.univ p z) (s:Nat) (t:Fin (n+1)):
    word p (s+t.val)=((p^s) (root n k)) t:=by
  unfold word head
  rw [Nat.add_comm s t.val,pow_add,mul_apply,iter_shift I _ t.val 0 (by simpa using t.isLt)]
  apply congrArg ((p^s) (root n k));apply Fin.ext;simp

theorem debruijn {n k:Nat} {p:Perm (State n k)} {z:Buffer n k}
    (I:Inv Safe Finset.univ p z):IsDeBruijn (n+1) (k+1) (word p):=by
  have hc:(Finset.univ:Finset (State n k)).card=(k+1)^(n+1):=by simp [State,Fintype.card_fun]
  have hm:root n k∈(Finset.univ:Finset (State n k)):=Finset.mem_univ _
  refine ⟨?_,?_⟩
  · intro i
    unfold word
    rw [pow_add,mul_apply,←hc,I.cycle.pow_card_apply hm]
  · intro i j hi hj H
    have E:(p^i) (root n k)=(p^j) (root n k):=by
      funext t
      have h:=H t.val t.isLt
      rw [word_at I i t,word_at I j t] at h
      exact h
    have M:i≡j [MOD (Finset.univ:Finset (State n k)).card]:=(I.cycle.pow_apply_eq_pow_apply hm).1 E
    rw [hc] at M
    simpa [Nat.ModEq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using M

theorem occ_diff {n k:Nat} {p:Perm (State n k)} {z:Buffer n k}
    (I:Inv Safe Finset.univ p z) (s L:Nat) (a:Fin (k+1)):
    (occ (word p) a s L:Int)-(occ (word p) (a-1) s L:Int)=
      pot z ((p^s) (root n k)) a-pot z ((p^(s+L)) (root n k)) a:=by
  induction L with
  | zero=>simp [occ_zero]
  | succ L ih=>
    rw [occ_succ,occ_succ,show s+(L+1)=(s+L)+1 by omega,pow_succ',mul_apply]
    have H:=pot_step (I.valid ((p^(s+L)) (root n k)) (Finset.mem_univ _)) a
    have Hiff:head ((p^(s+L)) (root n k))+1=a↔head ((p^(s+L)) (root n k))=a-1:=eq_sub_iff_add_eq.symm
    simp only [Hiff] at H
    change pot z ((p^(s+L)) (root n k)) a-pot z (p ((p^(s+L)) (root n k))) a=
      (if word p (s+L)=a then 1 else 0)-(if word p (s+L)=a-1 then 1 else 0) at H
    simp only [Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
    omega

def offset {k:Nat} (a:Fin (k+1)) (j:Nat):Fin (k+1):=a+⟨j%(k+1),Nat.mod_lt _ (by omega)⟩

theorem offset_zero {k:Nat} (a:Fin (k+1)):offset a 0=a:=by simp [offset]
theorem offset_succ {k:Nat} (a:Fin (k+1)) (j:Nat):offset a (j+1)=offset a j+1:=by
  unfold offset;rw [add_assoc];congr 1;apply Fin.ext;simp [Fin.val_add,Nat.mod_add_mod]
theorem offset_pred {k:Nat} (a:Fin (k+1)) (j:Nat):offset a (j+1)-1=offset a j:=by rw [offset_succ,add_sub_cancel_right]

theorem occ_arc {n k:Nat} {p:Perm (State n k)} {z:Buffer n k}
    (I:Inv Safe Finset.univ p z) (s L:Nat) (a:Fin (k+1)) (j:Nat):
    (occ (word p) (offset a j) s L:Int)-(occ (word p) a s L:Int)=
    (∑ i∈Finset.range j,pot z ((p^s) (root n k)) (offset a (i+1)))-
    (∑ i∈Finset.range j,pot z ((p^(s+L)) (root n k)) (offset a (i+1))) := by
  induction j with
  | zero=>simp [offset_zero]
  | succ j ih=>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    have H:=occ_diff I s L (offset a (j+1))
    rw [offset_pred] at H
    linarith

theorem interval_image {k:Nat} (a:Fin (k+1)) (j:Nat) (hj:j≤k+1):
    (Finset.range j).image (offset a)=interval a j:=by
  classical
  ext b
  rw [Finset.mem_image,interval_mem]
  constructor
  · rintro ⟨i,hi,rfl⟩
    simp only [Finset.mem_range] at hi
    unfold offset
    rw [show a+⟨i%(k+1),Nat.mod_lt _ (by omega)⟩-a=(⟨i%(k+1),Nat.mod_lt _ (by omega)⟩:Fin (k+1)) by abel]
    change i%(k+1)<j
    rwa [Nat.mod_eq_of_lt (by omega)]
  · intro h
    refine ⟨(b-a).val,Finset.mem_range.mpr h,?_⟩
    unfold offset
    have E:(⟨(b-a).val%(k+1),Nat.mod_lt _ (by omega)⟩:Fin (k+1))=b-a:=by
      apply Fin.ext;simp [Nat.mod_eq_of_lt (b-a).isLt]
    rw [E];abel

theorem offset_inj_on {k:Nat} (a:Fin (k+1)) (j:Nat) (hj:j≤k+1):
    Set.InjOn (offset a) (Finset.range j:Set Nat):=by
  intro i hi l hl H
  have Hi:i<j:=Finset.mem_range.mp hi
  have Hl:l<j:=Finset.mem_range.mp hl
  unfold offset at H
  have E:=congrArg Fin.val (add_left_cancel H)
  change i%(k+1)=l%(k+1) at E
  rwa [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at E

theorem occ_interval {n k:Nat} {p:Perm (State n k)} {z:Buffer n k}
    (I:Inv Safe Finset.univ p z) (s L:Nat) (a:Fin (k+1)) (j:Nat) (hj:j≤k+1):
    (occ (word p) (offset a j) s L:Int)-(occ (word p) a s L:Int)=
    (∑ b∈interval (a+1) j,pot z ((p^s) (root n k)) b)-
    (∑ b∈interval (a+1) j,pot z ((p^(s+L)) (root n k)) b):=by
  rw [occ_arc I s L a j]
  have E:∀ i,offset a (i+1)=offset (a+1) i:=by
    intro i;rw [offset_succ];unfold offset;abel
  simp only [E]
  rw [←interval_image (a+1) j hj,Finset.sum_image (offset_inj_on _ _ hj),Finset.sum_image (offset_inj_on _ _ hj)]

theorem bound {n k:Nat} (hk:4≤k) {p:Perm (State n k)} {z:Buffer n k}
    (I:Inv Safe Finset.univ p z) (s L:Nat) (a b:Fin (k+1)):
    occ (word p) a s L≤occ (word p) b s L+n+1:=by
  let j:Nat:=(a-b).val
  have hj:j<k+1:=(a-b).isLt
  have E:offset b j=a:=by
    unfold offset
    have EE:(⟨j%(k+1),Nat.mod_lt _ (by omega)⟩:Fin (k+1))=a-b:=by
      apply Fin.ext;change j%(k+1)=j;exact Nat.mod_eq_of_lt hj
    rw [EE];abel
  by_cases J:j=0
  · rw [J,offset_zero] at E
    rw [←E];omega
  by_cases J1:j=1
  · have H:a-1=b:=by rw [←E,J1,offset_pred,offset_zero]
    have D:=occ_diff I s L a
    rw [H] at D
    have H1:pot z ((p^s) (root n k)) a≤n+1:=(I.safe _ (Finset.mem_univ _)).2.2.1 a|>.2
    have H2:0≤pot z ((p^(s+L)) (root n k)) a:=(I.safe _ (Finset.mem_univ _)).2.2.1 a|>.1
    omega
  by_cases J2:j=k
  · have H:b-1=a:=by
      have V:offset b k=b-1:=by
        have E0:offset b (k+1)=b:=by simp [offset]
        rw [offset_succ] at E0
        exact eq_sub_iff_add_eq.mpr E0
      rw [J2,V] at E;exact E
    have D:=occ_diff I s L b
    rw [H] at D
    have H1:0≤pot z ((p^s) (root n k)) b:=(I.safe _ (Finset.mem_univ _)).2.2.1 b|>.1
    have H2:pot z ((p^(s+L)) (root n k)) b≤n+1:=(I.safe _ (Finset.mem_univ _)).2.2.1 b|>.2
    omega
  have H:=occ_interval I s L b j hj.le
  rw [E] at H
  have P:=(I.safe ((p^s) (root n k)) (Finset.mem_univ _)).2.2.2 (b+1) j (by omega) (by omega)
  have Q:=(I.safe ((p^(s+L)) (root n k)) (Finset.mem_univ _)).2.2.2 (b+1) j (by omega) (by omega)
  change _≤∑ x∈interval (b+1) j,pot z ((p^s) (root n k)) x ∧ (∑ x∈interval (b+1) j,pot z ((p^s) (root n k)) x)≤_ at P
  change _≤∑ x∈interval (b+1) j,pot z ((p^(s+L)) (root n k)) x ∧ (∑ x∈interval (b+1) j,pot z ((p^(s+L)) (root n k)) x)≤_ at Q
  omega

/-- A single safe terminal subsystem on an arbitrary alphabet of at
    least five letters yields an optimal-discrepancy de Bruijn word
    for order greater than the alphabet size. -/
theorem terminal_implies_debruijn {n k:Nat} (hk:4≤k) (hn:k+1<n+1)
    {S:Finset (State n k)} {p:Perm (State n k)} {z:Buffer n k}
    (I:Inv Safe S p z):
    ∃ w:Nat→Fin (k+1),IsDeBruijn (n+1) (k+1) w ∧
      ∀ s L a b,occ w a s L≤occ w b s L+n+1:=by
  obtain ⟨q,z',J⟩:=finish (by omega) hn (free_safe hk) I
  exact ⟨word q,debruijn J,fun s L a b=>bound hk J s L a b⟩
end GenericReservoirFinal

#print axioms GenericReservoirFinal.terminal_implies_debruijn
#print axioms GenericRegister.forced_representative
