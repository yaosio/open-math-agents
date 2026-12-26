import TernaryCoreRank
import TernaryCoreValid
import TernaryFinal

namespace TernaryCore
set_option maxHeartbeats 0
set_option maxRecDepth 10000
open Equiv Equiv.Perm TernaryRegister TernaryCoreIndex TernaryCoreStep TernaryCoreRank TernaryCoreValid TernaryGreedy BinaryGreedy

noncomputable def core (n:Nat) : Finset (State n) := by
  classical
  exact Finset.univ.image (@word n)

theorem mem_core {n:Nat} (s:State n) : s∈core n ↔ ∃ x:Ix n,word x=s := by
  classical
  simp [core]

theorem word_mem {n:Nat} (x:Ix n) : word x∈core n := (mem_core _).2 ⟨x,rfl⟩

noncomputable def wordEquiv (n:Nat) (hn:3≤n) : Ix n≃{s:State n // s∈core n} :=
  Equiv.ofBijective (fun x=>⟨word x,word_mem x⟩) ⟨fun x y h=>words_injective hn (congrArg Subtype.val h),by
    intro s
    obtain ⟨x,hx⟩:=(mem_core _).1 s.2
    exact ⟨x,Subtype.ext hx⟩⟩

noncomputable def p0 (n:Nat) (hn:3≤n) : Perm (State n) := by
  classical
  exact F n * (sigma n hn).extendDomain (wordEquiv n hn)

noncomputable def d0 (n:Nat) (hn:3≤n) (s:State n) : Fin 3 := by
  classical
  exact if h:s∈core n then depth ((wordEquiv n hn).symm ⟨s,h⟩) else 0

theorem p0_word {n:Nat} (hn:3≤n) (x:Ix n) : p0 n hn (word x)=word (G n hn x) := by
  classical
  unfold p0
  rw [mul_apply,show word x=(wordEquiv n hn x).val from rfl,extendDomain_apply_image]
  change F n (word (sigma n hn x))=word (next (sigma n hn x))
  exact (word_next (by omega) _).symm

theorem d0_word {n:Nat} (hn:3≤n) (x:Ix n) : d0 n hn (word x)=depth x := by
  classical
  unfold d0
  rw [dif_pos (word_mem x)]
  change depth ((wordEquiv n hn).symm ((wordEquiv n hn) x))=depth x
  rw [Equiv.symm_apply_apply]

theorem stable {n:Nat} (hn:3≤n) (s:State n) : F n s∈core n ↔ s∈core n := by
  constructor
  · intro hs
    obtain ⟨x,hx⟩:=(mem_core _).1 hs
    have H:word (next (prev x))=F n (word (prev x)):=word_next (by omega) _
    rw [next_prev (by omega),hx] at H
    exact (mem_core _).2 ⟨prev x,(F n).injective H.symm⟩
  · intro hs
    obtain ⟨x,rfl⟩:=(mem_core _).1 hs
    exact (mem_core _).2 ⟨next x,word_next (by omega) _⟩

theorem outside {n:Nat} (hn:3≤n) (s:State n) (h:s∉core n) : p0 n hn s=F n s := by
  classical
  unfold p0
  rw [mul_apply,extendDomain_apply_not_subtype _ _ h]

theorem cycle {n:Nat} (hn:3≤n) : (p0 n hn).IsCycleOn (↑(core n):Set (State n)) := by
  classical
  let g:Perm (State n):=(G n hn).extendDomain (wordEquiv n hn)
  have H:= (G_cycle hn).extendDomain (wordEquiv n hn)
  have E : ((↑) ∘ wordEquiv n hn '' (Set.univ:Set (Ix n))) = (↑(core n):Set (State n)) := by
    ext s
    simp only [Set.mem_image,Set.mem_univ,true_and,Function.comp_apply]
    exact (mem_core s).symm
  rw [E] at H
  apply BinaryGreedy.agrees_cycle H
  intro s hs
  obtain ⟨x,rfl⟩:=(mem_core _).1 hs
  rw [p0_word hn]
  symm
  change (G n hn).extendDomain (wordEquiv n hn) ((wordEquiv n hn x).val)=_
  rw [extendDomain_apply_image]
  rfl

theorem pure_word {n:Nat} (hn:3≤n) (a:Fin 3) :
    word (0,a-1,rLast n)=fun _=>a := by
  funext i
  rw [word_index]
  change (if h:i.val+n<n+1 then seed n 0 ⟨i.val+n,h⟩ else seed n 0 ⟨i.val+n-(n+1),by have hi:=i.isLt;omega⟩+1)+(a-1)=a
  by_cases h:i.val=0
  · simp [seed,h]
  · have hi:=i.isLt
    split
    · rename_i H; omega
    · simp [seed,show i.val+n-(n+1)=i.val-1 by omega,show i.val-1≠n by omega]

theorem pure_mem {n:Nat} (hn:3≤n) (a:Fin 3) : (fun _=>a)∈core n :=
  (mem_core _).2 ⟨(0,a-1,rLast n),pure_word hn a⟩

theorem pure_ne {n:Nat} (hn:3≤n) (a:Fin 3) : d0 n hn (fun _=>a)≠a := by
  rw [←pure_word hn a,d0_word hn]
  fin_cases a <;> simp [depth,rLast,show ¬n≤n-2 by omega]

theorem valid {n:Nat} (hn:3≤n) (s:State n) (hs:s∈core n) : Valid (p0 n hn) (d0 n hn) s := by
  obtain ⟨x,rfl⟩:=(mem_core _).1 hs
  have H:=depth_valid hn x
  unfold Valid partner
  rw [p0_word hn,d0_word hn,d0_word hn,G_eq]
  rcases H with H|H
  · rw [H.1]
    exact Or.inl ⟨word_next (by omega) x,H.2⟩
  · right
    refine ⟨?_,H.2⟩
    calc
      word (next (sigmaMap n hn x)) = F n (word (sigmaMap n hn x)) := word_next (by omega) _
      _ = F n (changeHead (word x) (depth x-(head (word x)+1))) := congrArg (F n) (word_sigma hn x H.1)

def Boundary (n:Nat) (hn:3≤n) : Prop :=
  ∀ S:Finset (State n), core n⊆S → (∀ x,F n x∈S ↔ x∈S) →
    (∀ x∈core n,p0 n hn x=F n x → partner (d0 n hn) x∈S) →
    (∀ x∈S,x∉core n → ∀ b:Fin 3,changeHead x b∈S) →
    ∀ x∈core n,∀ b:Fin 3,changeHead x b∈S

noncomputable def spec (n:Nat) (hn:3≤n) (B:Boundary n hn) : CoreSpec n where
  core:=core n
  p:=p0 n hn
  d:=d0 n hn
  root_mem:=pure_mem hn 0
  stable:=stable hn
  cycle:=cycle hn
  outside:=outside hn
  valid:=valid hn
  pure_mem:=pure_mem hn
  pure_ne:=pure_ne hn
  boundary:=B

end TernaryCore
#print axioms TernaryCore.spec
