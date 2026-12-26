import GenericReservoirJoin
import BinaryGreedy
import Mathlib.Tactic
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
#print axioms GenericAssembly.extend
#print axioms GenericAssembly.finish
