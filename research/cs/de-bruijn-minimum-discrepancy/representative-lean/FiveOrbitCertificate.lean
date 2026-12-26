import FiveFastKey
import GenericUniformSafe
import GenericOrbitEdits
import NumberedTerminalJoin
import Mathlib.Tactic
namespace FiveOrbitCertificate
open Equiv Equiv.Perm FiveRegister FiveCanonical FiveWordCode
  GenericAssembly GenericReservoirSafe GenericReservoirStar
  GenericReservoirJoin GenericFree GenericTerminal NumberedTerminalJoin BinaryGreedy
set_option maxHeartbeats 0

-- FiveRegister is the general register specialized to five letters.
theorem F_eq (n:Nat) : F n=GenericRegister.F n 4:=rfl

structure Row where
  word:Nat
  key:Nat
  rank:Nat
  kind:Nat
  packed:Nat
  deriving DecidableEq,Inhabited

def rep (n:Nat) (r:Row):State n:=decode n 5 r.word
def anchor (r:Row):Fin 5:=⟨((r.kind-1)/5)%5,Nat.mod_lt _ (by decide)⟩
def depth (r:Row):Fin 5:=⟨(r.kind-1)%5,Nat.mod_lt _ (by decide)⟩
def col (r:Row):Fin 5 → Int:=
  if r.kind=0 then fun _=>1
  else if r.kind ≤ 25 then GenericReservoirStar.star (anchor r) (depth r)
  else fun a=>Int.ofNat ((r.packed / 8^a.val)%8)

structure Table (n:Nat) where
  size:Nat
  row:Nat → Row
  rawFind:Nat → Nat
  ranks:Nat → Nat

def find {n:Nat} (D:Table n) (s:State n):Option Nat:=
  let k:=FiveFastKey.fastKey s
  let j:=D.rawFind k
  if j < D.size ∧ (D.row j).key=k then some j else none

theorem find_some {n:Nat} {D:Table n} {s:State n} {j:Nat}
    (h:find D s=some j):j < D.size ∧ (D.row j).key=FiveFastKey.fastKey s :=by
  unfold find at h
  dsimp at h
  split at h
  · rename_i H
    have E:=Option.some.inj h
    subst j;exact H
  · contradiction

theorem find_eq_of_cycle {n:Nat} (hn:0 < n) (D:Table n) {s t:State n}
    (h:(F n).SameCycle s t):find D s=find D t:=by
  unfold find;rw [(FiveFastKey.fastKey_iff hn).2 h]

structure Core (n:Nat) where
  memB:State n → Bool
  p:Perm (State n)
  rank:State n → Nat
  color:State n → Fin 5 → Int

noncomputable def C {n:Nat} (A:Core n):Finset (State n):=Finset.univ.filter (fun x=>A.memB x=true)
theorem mem_C {n:Nat} (A:Core n) (x:State n):x∈C A↔A.memB x=true:=by
  simp [C]

def containsB {n:Nat} (A:Core n) (D:Table n) (x:State n):Bool:=A.memB x || (find D x).isSome

noncomputable def S {n:Nat} (A:Core n) (D:Table n):Finset (State n):=Finset.univ.filter (fun x=>containsB A D x=true)
theorem mem_S {n:Nat} (A:Core n) (D:Table n) (x:State n):x∈S A D↔containsB A D x=true:=by
  simp [S]

def id {n:Nat} (A:Core n) (D:Table n) (x:State n):Nat:=
  if A.memB x then A.rank x else (D.row ((find D x).getD D.size)).rank

def buf {n:Nat} (A:Core n) (D:Table n) (x:State n):Fin 5 → Int:=
  if A.memB x then A.color x else col (D.row ((find D x).getD D.size))

theorem mem_of_core {n:Nat} (A:Core n) (D:Table n) {x:State n} (h:x∈C A):x∈S A D:=by
  rw [mem_C] at h;rw [mem_S];simp [containsB,h]

theorem mem_of_find {n:Nat} (A:Core n) (D:Table n) {x:State n} {j:Nat}
    (h:find D x=some j):x∈S A D:=by rw [mem_S];simp [containsB,h]

theorem core_or_find {n:Nat} {A:Core n} {D:Table n} {x:State n} (h:x∈S A D):
    x∈C A ∨ ∃ j,find D x=some j:=by
  rw [mem_S,containsB] at h
  rw [Bool.or_eq_true] at h
  rcases h with H|H
  · exact Or.inl ((mem_C A x).2 H)
  · exact Or.inr (Option.isSome_iff_exists.mp H)

theorem stable_S {n:Nat} (hn:0 < n) (A:Core n) (D:Table n)
    (h:∀ x,F n x∈C A↔x∈C A):
    ∀ x,F n x∈S A D↔x∈S A D:=by
  intro x
  have H:A.memB (F n x)=A.memB x:=by
    have Hx:=h x
    rw [mem_C,mem_C] at Hx
    exact Bool.eq_iff_iff.mpr Hx
  have Hf:find D (F n x)=find D x:=find_eq_of_cycle hn D SameCycle.rfl.apply_right.symm
  rw [mem_S,mem_S]
  unfold containsB
  rw [H,Hf]

theorem find_orbit {n:Nat} (hn:0 < n) (D:Table n)
    (hkey:∀j < D.size,(D.row j).key=FiveFastKey.fastKey (rep n (D.row j)))
    (hinv:∀j < D.size,find D (rep n (D.row j))=some j)
    (j:Nat) (hj:j < D.size) (x:State n):
    find D x=some j ↔ (F n).SameCycle (rep n (D.row j)) x :=by
  constructor
  · intro H
    have E:FiveFastKey.fastKey (rep n (D.row j))=FiveFastKey.fastKey x:=
      (hkey j hj).symm.trans (find_some H).2
    exact (FiveFastKey.fastKey_iff hn).1 E
  · intro H
    rw [←find_eq_of_cycle hn D H,hinv j hj]

theorem ordinary_orbit_buffer {n:Nat} (hn:0 < n) (A:Core n) (D:Table n)
    (hdis:∀ x∈C A,find D x=none)
    {s:State n} {j:Nat} (h:find D s=some j):
    buf A D s=col (D.row j) :=by
  have H:A.memB s=false:=by
    cases E:A.memB s
    · rfl
    · have J:=hdis s ((mem_C A s).mpr E)
      rw [h] at J
      contradiction
  simp [buf,H,h]

/-- Safety of the ordinary orbit need only be justified once from its
representative. Uniform and star classes avoid explicit phase expansion. -/
theorem row_safe {n:Nat} (r:Row)
    (hkind:if r.kind=0 then ¬(F n).SameCycle (fun _=>0) (rep n r)
      else if r.kind ≤ 25 then Free (rep n r)
      else ∀ t,(F n).SameCycle (rep n r) t → Safe t (col r)):
    ∀ t,(F n).SameCycle (rep n r) t → Safe t (col r) :=by
  intro t ht
  by_cases h0:r.kind=0
  · simp only [h0,if_true] at hkind ⊢
    unfold col
    rw [if_pos h0]
    exact GenericUniformSafe.uniform_orbit_safe hkind ht
  · by_cases h1:r.kind ≤ 25
    · simp [h0,h1] at hkind
      unfold col;rw [if_neg h0,if_pos h1]
      exact free_safe (by decide) t (GenericRegister.free_cycle (by decide) hkind ht) (anchor r) (depth r)
    · simp only [if_neg h0,if_neg h1] at hkind
      exact hkind t ht

/-- All abstract conditions are per row, per numbered part, or per
representative. This theorem never requires the certificate to list
the states of an ordinary orbit. -/
theorem assemble {n:Nat} (hn:5 < n+1) (A:Core n) (D:Table n)
    (M:Nat) (hm:0 < M)
    (hstable:∀ x,F n x∈C A↔x∈C A)
    (houtside:∀ x,x∉C A → A.p x=F n x)
    (hpc:∀x∈C A,A.p x∈C A)
    (hcv:∀x∈C A,Valid A.p A.color x)
    (hcs:∀x∈C A,Safe x (A.color x))
    (hcr:∀x∈C A,A.rank x < M ∧ D.size ≤ D.ranks (A.rank x))
    (hcc:∀ r < M,D.size ≤ D.ranks r → A.p.IsCycleOn ((C A).filter (fun x=>A.rank x=r):Set (State n)))
    (hdis:∀x∈C A,find D x=none)
    (hkey:∀j < D.size,(D.row j).key=FiveFastKey.fastKey (rep n (D.row j)))
    (hinv:∀j < D.size,find D (rep n (D.row j))=some j)
    (hrank:∀j < D.size,(D.row j).rank < M ∧ D.ranks (D.row j).rank=j)
    (hranks:∀r < M,D.ranks r < D.size → (D.row (D.ranks r)).rank=r)
    (hsafe:∀j < D.size,if (D.row j).kind=0 then ¬(F n).SameCycle (fun _=>0) (rep n (D.row j))
      else if (D.row j).kind ≤ 25 then Free (rep n (D.row j))
      else ∀ t,(F n).SameCycle (rep n (D.row j)) t → Safe t (col (D.row j)))
    (hforced:∀w < 3^(n+1),containsB A D (decode n 3 w)=true)
    (hseed:∃ x,containsB A D x=true∧Free x)
    (hcb:∀x∈C A,∀a,containsB A D (Function.update x 0 a)=true)
    (hob:∀j < D.size,25 < (D.row j).kind → ∀ i a,containsB A D (Function.update (rep n (D.row j)) i a)=true)
    (hparent:∀ (r : Nat), 0 < r  →  r < M  →  ∃ (x y : State n),containsB A D x=true∧containsB A D y=true∧
      id A D x < r∧id A D y=r∧(∀i,i≠0 → x i=y i)∧
      (∀a,buf A D y a=buf A D x a+token a (head x+1)-token a (head y+1))):
    ∃ p,Inv Safe (S A D) p (buf A D):=by
  classical
  have hn0:0 < n:=by omega
  have stable:=stable_S hn0 A D hstable
  have not_core {x:State n} {j:Nat} (h:find D x=some j):A.memB x=false:=by
    cases E:A.memB x
    · rfl
    · have H:=hdis x ((mem_C A x).2 E);rw [h] at H;contradiction
  have idOrd {x:State n} {j:Nat} (h:find D x=some j):id A D x=(D.row j).rank:=by
    simp [id,not_core h,h]
  have idCore {x:State n} (h:x∈C A):id A D x=A.rank x:=by
    simp [id,(mem_C A x).1 h]
  have bufCore {x:State n} (h:x∈C A):buf A D x=A.color x:=by
    simp [buf,(mem_C A x).1 h]
  have hid:∀x∈S A D,id A D x < M:=by
    intro x hx
    rcases core_or_find hx with H|⟨j,H⟩
    · rw [idCore H];exact (hcr x H).1
    · rw [idOrd H];exact (hrank j (find_some H).1).1
  have pieces:∀ r < M,A.p.IsCycleOn (part (S A D) (id A D) r:Set (State n)):=by
    intro r hr
    by_cases H:D.ranks r < D.size
    · let j:=D.ranks r
      have hj:j < D.size:=H
      have hEq:part (S A D) (id A D) r=orbit (F n) (rep n (D.row j)):=by
        ext x
        rw [part,Finset.mem_filter,mem_orbit,←find_orbit hn0 D hkey hinv j hj]
        constructor
        · rintro ⟨hx,hi⟩
          rcases core_or_find hx with hc|⟨l,hl⟩
          · rw [idCore hc] at hi
            have B: D.size ≤ D.ranks r:=hi ▸ (hcr x hc).2
            omega
          · rw [idOrd hl] at hi
            have B: D.ranks r=l:=hi ▸ (hrank l (find_some hl).1).2
            rwa [←B] at hl
        · intro hx
          exact ⟨mem_of_find A D hx,(idOrd hx).trans (hranks r hr H)⟩
      rw [hEq]
      apply agrees_cycle (orbit_cycle (F n) _)
      intro x hx
      have Hf:find D x=some j:=(find_orbit hn0 D hkey hinv j hj x).2 ((mem_orbit _ _ _).1 hx)
      exact houtside x (fun hc=>by rw [hdis x hc] at Hf;contradiction)
    · have Hle:D.size ≤ D.ranks r:=by omega
      have E:part (S A D) (id A D) r=(C A).filter (fun x=>A.rank x=r):=by
        ext x
        simp only [part,Finset.mem_filter]
        constructor
        · rintro ⟨hx,hi⟩
          rcases core_or_find hx with hc|⟨j,hj⟩
          · exact ⟨hc,(idCore hc).symm.trans hi⟩
          · rw [idOrd hj] at hi
            have B:D.ranks r=j:=hi ▸ (hrank j (find_some hj).1).2
            have :=(find_some hj).1
            omega
        · rintro ⟨hx,hi⟩
          exact ⟨mem_of_core A D hx,(idCore hx).trans hi⟩
      rw [E]
      exact hcc r hr Hle
  have hv:∀ x∈S A D,Valid A.p (buf A D) x:=by
    intro x hx
    rcases core_or_find hx with HC|⟨j,H⟩
    · obtain ⟨c,E,V⟩:=hcv x HC
      exact ⟨c,E,fun a=>by rw [bufCore HC,bufCore (hpc x HC)];exact V a⟩
    · have J:x∉C A:=fun HC=>by rw [hdis x HC] at H;contradiction
      have H':find D (F n x)=some j:=by rw [find_eq_of_cycle hn0 D SameCycle.rfl.apply_right.symm,H]
      refine ⟨head x+1,?_,?_⟩
      · rw [houtside x J];rfl
      · intro a
        rw [houtside x J,ordinary_orbit_buffer hn0 A D hdis H,ordinary_orbit_buffer hn0 A D hdis H']
        change col (D.row j) a=col (D.row j) a+token a (head x+1)-token a (head x+1)
        abel
  have hs:∀ x∈S A D,Safe x (buf A D x):=by
    intro x hx
    rcases core_or_find hx with HC|⟨j,H⟩
    · rw [bufCore HC];exact hcs x HC
    · have hj: j < D.size:=(find_some H).1
      rw [ordinary_orbit_buffer hn0 A D hdis H]
      exact row_safe _ (hsafe j hj) x ((find_orbit hn0 D hkey hinv j hj x).1 H)
  have hfor:∀ x,¬Free x → x∈S A D:=by
    intro x H
    obtain ⟨t,ht,ht3⟩:=GenericRegister.forced_representative (by decide:2 ≤ 4) x H
    obtain ⟨w,hw,E⟩:=decode3_covers t ht3
    have Hs:decode n 3 w∈S A D:=(mem_S A D _).2 (hforced w hw)
    rw [E] at Hs
    exact (same_mem stable ht).2 Hs
  have hSeed:∃x∈S A D,Free x:=by
    obtain ⟨x,hx,H⟩:=hseed
    exact ⟨x,(mem_S A D _).2 hx,H⟩
  have hbound:∀x y,x∈S A D → ¬Flexible (buf A D) x → Edge x y → y∈S A D:=by
    intro x y hx hflex he
    obtain ⟨_,_,i,a,E⟩:=he
    subst y
    rcases core_or_find hx with HC|⟨j,H⟩
    · exact GenericOrbitEdits.head_boundary stable hstable (fun t ht b=>(mem_S A D _).2 (hcb t ht b)) HC i a
    · have hj: j < D.size:=(find_some H).1
      have Hk:25 < (D.row j).kind:=by
        by_contra! hk
        apply hflex
        by_cases H0:(D.row j).kind=0
        · refine ⟨0,0,?_⟩
          intro t ht
          have Ht:find D t=some j:=by rw [←find_eq_of_cycle hn0 D ht,H]
          rw [ordinary_orbit_buffer hn0 A D hdis Ht]
          simp only [col,H0,if_true]
          funext a
          unfold GenericReservoirStar.star
          abel
        · refine ⟨anchor (D.row j),depth (D.row j),?_⟩
          intro t ht
          have Ht:find D t=some j:=by rw [←find_eq_of_cycle hn0 D ht,H]
          rw [ordinary_orbit_buffer hn0 A D hdis Ht]
          simp [col,H0,hk]
      exact GenericOrbitEdits.edit_boundary stable (fun i a=>(mem_S A D _).2 (hob j hj Hk i a))
        ((find_orbit hn0 D hkey hinv j hj x).1 H) i a
  refine numbered_terminal (id A D) M hm A.p (buf A D) hid pieces hv ?_ stable ?_ hs hfor hSeed hbound
  · intro r hr0 hr
    obtain ⟨x,y,hx,hy,hi,hj,ht,htr⟩:=hparent r hr0 hr
    exact ⟨x,y,Finset.mem_filter.mpr ⟨(mem_S A D _).2 hx,hi⟩,
      Finset.mem_filter.mpr ⟨(mem_S A D _).2 hy,hj⟩,ht,htr⟩
  · intro x hx
    exact houtside x (fun HC=>hx (mem_of_core A D HC))


end FiveOrbitCertificate
#print axioms FiveOrbitCertificate.row_safe
#print axioms FiveOrbitCertificate.find_orbit
#print axioms FiveOrbitCertificate.assemble
