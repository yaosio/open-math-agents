import LocalCheck
import ChooseAlt
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Fin.VecNotation

namespace PrismInterface
open SimpleGraph PrismLocal

abbrev P0Type (n : ℕ) := Fin n × Fin 2

def ports {n : ℕ} (u₁ v₁ u₂ v₂ : Fin n) : Fin 8 → P0Type n :=
  ![(u₁,0),(v₁,0),(v₂,0),(u₂,0),(u₁,1),(v₁,1),(v₂,1),(u₂,1)]
def oldPort {n : ℕ} (u₁ v₁ u₂ v₂ : Fin n) (h11 : u₁ ≠ v₁) (h22 : u₂ ≠ v₂)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ v₂) (h21 : v₁ ≠ u₂) (h23 : v₁ ≠ v₂) : Fin 8 ↪ P0Type n :=
  ⟨ports u₁ v₁ u₂ v₂, by intro x y h; fin_cases x <;> fin_cases y <;> simp_all [ports,ne_comm]⟩

def oldEmb {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) : P0Type n ↪ V × Fin 2 :=
  ⟨fun p => (e (Sum.inl p.1),p.2),by rintro ⟨a,b⟩ ⟨c,d⟩ h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; exact Prod.ext (Sum.inl.inj (e.injective h1)) h2⟩

def sqPorts : Fin 8 → Fin 4 × Fin 2 := ![(0,0),(1,0),(3,0),(2,0),(0,1),(1,1),(3,1),(2,1)]
def newEmb {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) : Fin 8 ↪ V × Fin 2 :=
  ⟨fun x => (e (Sum.inr (sqPorts x).1),(sqPorts x).2), by
    intro x y h; have h1 := Sum.inr.inj (e.injective (congrArg Prod.fst h)); have h2 := congrArg Prod.snd h
    have h3 : sqPorts x = sqPorts y := Prod.ext h1 h2
    have hinj : Function.Injective sqPorts := by decide
    exact hinj h3⟩

lemma old_new_ne {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) (p : P0Type n) (x : Fin 8) :
    oldEmb e p ≠ newEmb e x := by
  intro h; have h1 := e.injective (congrArg Prod.fst h); cases h1

def localEmb {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) (i : Fin 8 ↪ P0Type n) : Fin 16 ↪ V × Fin 2 :=
  ⟨fun z => if h : z.val < 8 then oldEmb e (i ⟨z.val,h⟩) else newEmb e ⟨z.val-8,by omega⟩,by
    intro x y h
    by_cases hx : x.val<8 <;> by_cases hy : y.val<8 <;> simp only [dif_pos,dif_neg,hx,hy] at h
    · have h1 := i.injective ((oldEmb e).injective h)
      exact Fin.ext (congrArg (fun z : Fin 8 => z.val) h1)
    · exact False.elim (old_new_ne e _ _ h)
    · exact False.elim (old_new_ne e _ _ h.symm)
    · have h1 := (newEmb e).injective h
      apply Fin.ext
      have hh := congrArg (fun z : Fin 8 => z.val) h1
      simp at hh
      omega⟩

lemma local_old {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) (i : Fin 8 ↪ P0Type n) (x : Fin 8) :
    localEmb e i (t x) = oldEmb e (i x) := by
  change (if h : (t x).val < 8 then oldEmb e (i ⟨(t x).val,h⟩) else newEmb e ⟨(t x).val-8,by omega⟩) = _
  have h : (t x).val < 8 := x.isLt
  rw [dif_pos h]
  rfl
lemma local_new {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) (i : Fin 8 ↪ P0Type n) (x : Fin 8) :
    localEmb e i (Fin.natAdd 8 x) = newEmb e x := by
  change (if h : (Fin.natAdd 8 x).val < 8 then oldEmb e (i ⟨(Fin.natAdd 8 x).val,h⟩) else newEmb e ⟨(Fin.natAdd 8 x).val-8,by omega⟩) = _
  have h : ¬ (Fin.natAdd 8 x).val < 8 := by simp [Fin.natAdd]
  rw [dif_neg h]
  congr 1
  apply Fin.ext
  simp [Fin.natAdd]

lemma local_old_iff {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) (i : Fin 8 ↪ P0Type n)
    (z : Fin 16) (p : P0Type n) :
    localEmb e i z = oldEmb e p ↔ ∃ x : Fin 8, z = t x ∧ i x = p := by
  constructor
  · intro h
    by_cases hz : z.val < 8
    · let x : Fin 8 := ⟨z.val,hz⟩
      have he : z = t x := Fin.ext rfl
      refine ⟨x,he,?_⟩
      rw [he,local_old] at h
      exact (oldEmb e).injective h
    · let x : Fin 8 := ⟨z.val-8,by omega⟩
      have he : z = Fin.natAdd 8 x := by apply Fin.ext; simp [x,Fin.natAdd]; omega
      rw [he,local_new] at h
      exact False.elim (old_new_ne e p x h.symm)
  · rintro ⟨x,rfl,rfl⟩; exact local_old e i x
lemma local_new_iff {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) (i : Fin 8 ↪ P0Type n)
    (z : Fin 16) (x : Fin 8) : localEmb e i z = newEmb e x ↔ z = Fin.natAdd 8 x := by
  rw [← local_new e i x]
  exact (localEmb e i).injective.eq_iff

lemma cover_emb {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) (w : V × Fin 2) :
    (∃ p, oldEmb e p = w) ∨ ∃ x, newEmb e x = w := by
  obtain ⟨v,l⟩ := w
  cases hv : e.symm v with
  | inl u => left; exact ⟨(u,l), Prod.ext (by change e (Sum.inl u) = v; rw [← hv]; simp) rfl⟩
  | inr q => right
             have hs : Function.Surjective sqPorts := by decide
             obtain ⟨x,hx⟩ := hs (q,l)
             exact ⟨x,by change (e (Sum.inr (sqPorts x).1),(sqPorts x).2) = (v,l); rw [hx]; simp [← hv]⟩

def rungGraph := EGraph ([(0,4),(1,5),(2,6),(3,7)] : List (Fin 8 × Fin 8))
def squareGraph := EGraph ([(0,1),(1,2),(2,3),(0,3),(4,5),(5,6),(6,7),(4,7),(0,4),(1,5),(2,6),(3,7)] : List (Fin 8 × Fin 8))
instance : DecidableRel rungGraph.Adj := inferInstanceAs (DecidableRel (EGraph _).Adj)
instance : DecidableRel squareGraph.Adj := inferInstanceAs (DecidableRel (EGraph _).Adj)
lemma base_union : oldBase = match0 ⊔ rungGraph := by ext x y; exact (by decide : ∀ u v : Fin 8, oldBase.Adj u v ↔ (match0 ⊔ rungGraph).Adj u v) x y
lemma long_old_iff : ∀ x y : Fin 8, longBase.Adj (t x) (t y) ↔ rungGraph.Adj x y := by decide
lemma long_mix_iff : ∀ x y : Fin 8, longBase.Adj (t x) (Fin.natAdd 8 y) ↔ x = y := by decide
lemma long_new_iff : ∀ x y : Fin 8, longBase.Adj (Fin.natAdd 8 x) (Fin.natAdd 8 y) ↔ squareGraph.Adj x y := by decide

lemma map_long_old {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) (i : Fin 8 ↪ P0Type n) (p q : P0Type n) :
    (longBase.map (localEmb e i)).Adj (oldEmb e p) (oldEmb e q) ↔ (rungGraph.map i).Adj p q := by
  rw [SimpleGraph.map_adj, SimpleGraph.map_adj]
  constructor
  · rintro ⟨a,b,hab,ha,hb⟩
    obtain ⟨x,rfl,hx⟩ := (local_old_iff e i a p).1 ha
    obtain ⟨y,rfl,hy⟩ := (local_old_iff e i b q).1 hb
    exact ⟨x,y,(long_old_iff x y).1 hab,hx,hy⟩
  · rintro ⟨x,y,hxy,hx,hy⟩
    exact ⟨t x,t y,(long_old_iff x y).2 hxy,(local_old_iff e i _ _).2 ⟨x,rfl,hx⟩,(local_old_iff e i _ _).2 ⟨y,rfl,hy⟩⟩
lemma map_long_mix {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) (i : Fin 8 ↪ P0Type n) (p : P0Type n) (y : Fin 8) :
    (longBase.map (localEmb e i)).Adj (oldEmb e p) (newEmb e y) ↔ i y = p := by
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨a,b,hab,ha,hb⟩
    obtain ⟨x,rfl,hx⟩ := (local_old_iff e i a p).1 ha
    rw [(local_new_iff e i _ _).1 hb] at hab
    rwa [← (long_mix_iff x y).1 hab]
  · intro h
    exact ⟨t y,Fin.natAdd 8 y,(long_mix_iff y y).2 rfl,(local_old_iff e i _ _).2 ⟨y,rfl,h⟩,local_new e i y⟩
lemma map_long_new {n : ℕ} {V : Type*} (e : (Fin n ⊕ Fin 4) ≃ V) (i : Fin 8 ↪ P0Type n) (x y : Fin 8) :
    (longBase.map (localEmb e i)).Adj (newEmb e x) (newEmb e y) ↔ squareGraph.Adj x y := by
  rw [← local_new e i x,← local_new e i y,SimpleGraph.map_adj_apply,long_new_iff]

end PrismInterface

namespace PrismInterface
open SimpleGraph PrismLocal

def ExpAdj {n : ℕ} (G₀ : SimpleGraph (Fin n)) (u₁ v₁ u₂ v₂ : Fin n) : (Fin n ⊕ Fin 4) → (Fin n ⊕ Fin 4) → Prop
  | Sum.inl u, Sum.inl v => G₀.Adj u v ∧ s(u,v) ≠ s(u₁,v₁) ∧ s(u,v) ≠ s(u₂,v₂)
  | Sum.inl u, Sum.inr k => (u = u₁ ∧ k = 0) ∨ (u = v₁ ∧ k = 1) ∨ (u = u₂ ∧ k = 2) ∨ (u = v₂ ∧ k = 3)
  | Sum.inr k, Sum.inl u => (u = u₁ ∧ k = 0) ∨ (u = v₁ ∧ k = 1) ∨ (u = u₂ ∧ k = 2) ∨ (u = v₂ ∧ k = 3)
  | Sum.inr j, Sum.inr k =>
    let f (p q : Fin 4) : Prop := (p = 0 ∧ (q = 1 ∨ q = 2)) ∨ (p = 3 ∧ (q = 1 ∨ q = 2))
    f j k ∨ f k j

lemma match_cases : ∀ a b : Fin 8, match0.Adj a b ↔
  (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) ∨ (a=2 ∧ b=3) ∨ (a=3 ∧ b=2) ∨
  (a=4 ∧ b=5) ∨ (a=5 ∧ b=4) ∨ (a=6 ∧ b=7) ∨ (a=7 ∧ b=6) := by decide
lemma rung_cases' : ∀ a b : Fin 8, rungGraph.Adj a b ↔
  (a=0 ∧ b=4) ∨ (a=4 ∧ b=0) ∨ (a=1 ∧ b=5) ∨ (a=5 ∧ b=1) ∨
  (a=2 ∧ b=6) ∨ (a=6 ∧ b=2) ∨ (a=3 ∧ b=7) ∨ (a=7 ∧ b=3) := by decide

section Exp
variable {n : ℕ} {V : Type*} (G₀ : SimpleGraph (Fin n)) (G : SimpleGraph V)
  (u₁ v₁ u₂ v₂ : Fin n) (e : (Fin n ⊕ Fin 4) ≃ V)
  (h11 : u₁ ≠ v₁) (h22 : u₂ ≠ v₂) (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ v₂) (h21 : v₁ ≠ u₂) (h23 : v₁ ≠ v₂)


lemma mapped_match (p q : P0Type n) : (match0.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).Adj p q ↔
    p.2 = q.2 ∧ (s(p.1,q.1) = s(u₁,v₁) ∨ s(p.1,q.1) = s(u₂,v₂)) := by
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨x,y,hxy,rfl,rfl⟩
    rcases (match_cases x y).1 hxy with h | h | h | h | h | h | h | h <;>
      rcases h with ⟨rfl,rfl⟩ <;> simp [oldPort,ports,Sym2.eq_iff]
  · rintro ⟨hl,hp⟩
    rcases p with ⟨a,l⟩; rcases q with ⟨b,m⟩
    change l = m at hl; subst m
    change s(a,b)=s(u₁,v₁) ∨ s(a,b)=s(u₂,v₂) at hp
    simp only [Sym2.eq_iff] at hp
    rcases hp with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · fin_cases l
      · exact ⟨0,1,by decide,rfl,rfl⟩
      · exact ⟨4,5,by decide,rfl,rfl⟩
    · fin_cases l
      · exact ⟨1,0,by decide,rfl,rfl⟩
      · exact ⟨5,4,by decide,rfl,rfl⟩
    · fin_cases l
      · exact ⟨3,2,by decide,rfl,rfl⟩
      · exact ⟨7,6,by decide,rfl,rfl⟩
    · fin_cases l
      · exact ⟨2,3,by decide,rfl,rfl⟩
      · exact ⟨6,7,by decide,rfl,rfl⟩

lemma mapped_rungs (p q : P0Type n) : (rungGraph.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).Adj p q → p.1 = q.1 ∧ p.2 ≠ q.2 := by
  intro h
  obtain ⟨x,y,hxy,rfl,rfl⟩ := (SimpleGraph.map_adj (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23) rungGraph p q).1 h
  rcases (rung_cases' x y).1 hxy with h | h | h | h | h | h | h | h <;>
    rcases h with ⟨rfl,rfl⟩ <;> simp [oldPort,ports]

lemma local_le_prism (he₁ : G₀.Adj u₁ v₁) (he₂ : G₀.Adj u₂ v₂) : oldBase.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23) ≤ (G₀ □ (⊤ : SimpleGraph (Fin 2))) := by
  rw [base_union,PrismChooseAlt.map_sup_graph]
  intro p q h
  rcases h with h|h
  · obtain ⟨hl,he⟩ := (mapped_match u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23 p q).1 h
    apply Or.inl
    refine ⟨?_,hl⟩
    change s(p.1,q.1) ∈ G₀.edgeSet
    rcases he with he|he <;> rw [he] <;> assumption
  · exact Or.inr ((mapped_rungs u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23 p q h).symm)

lemma oldold (hadj : ∀ a b, G.Adj (e a) (e b) ↔ ExpAdj G₀ u₁ v₁ u₂ v₂ a b)
    (p q : P0Type n) : ((G □ (⊤ : SimpleGraph (Fin 2)))).Adj ((oldEmb e) p) ((oldEmb e) q) ↔ ((G₀ □ (⊤ : SimpleGraph (Fin 2)))).Adj p q ∧ ¬ (match0.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).Adj p q := by
  rw [mapped_match u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23 p q]
  change (G.Adj (e (Sum.inl p.1)) (e (Sum.inl q.1)) ∧ p.2 = q.2 ∨
      p.2 ≠ q.2 ∧ e (Sum.inl p.1) = e (Sum.inl q.1)) ↔ _
  rw [hadj]
  simp only [ExpAdj, Equiv.apply_eq_iff_eq,Sum.inl.injEq,SimpleGraph.boxProd_adj,SimpleGraph.top_adj]
  tauto

lemma oldnew (hadj : ∀ a b, G.Adj (e a) (e b) ↔ ExpAdj G₀ u₁ v₁ u₂ v₂ a b)
    (p : P0Type n) (x : Fin 8) : ((G □ (⊤ : SimpleGraph (Fin 2)))).Adj ((oldEmb e) p) ((newEmb e) x) ↔ (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23) x = p := by
  rcases p with ⟨v,l⟩
  change (G.Adj (e (Sum.inl v)) (e (Sum.inr (sqPorts x).1)) ∧ l = (sqPorts x).2 ∨
      l ≠ (sqPorts x).2 ∧ e (Sum.inl v) = e (Sum.inr (sqPorts x).1)) ↔ ports u₁ v₁ u₂ v₂ x = (v,l)
  rw [hadj]
  simp only [Equiv.apply_eq_iff_eq,Sum.inl_ne_inr,and_false,or_false]
  fin_cases x <;> simp [ExpAdj,sqPorts,ports,Prod.ext_iff,eq_comm]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma newnew (hadj : ∀ a b, G.Adj (e a) (e b) ↔ ExpAdj G₀ u₁ v₁ u₂ v₂ a b)
    (x y : Fin 8) : ((G □ (⊤ : SimpleGraph (Fin 2)))).Adj ((newEmb e) x) ((newEmb e) y) ↔ squareGraph.Adj x y := by
  change (G.Adj (e (Sum.inr (sqPorts x).1)) (e (Sum.inr (sqPorts y).1)) ∧ (sqPorts x).2 = (sqPorts y).2 ∨
    (sqPorts x).2 ≠ (sqPorts y).2 ∧ e (Sum.inr (sqPorts x).1) = e (Sum.inr (sqPorts y).1)) ↔ _
  rw [hadj]
  simp only [Equiv.apply_eq_iff_eq,Sum.inr.injEq,ExpAdj]
  have hn : ∀ x y : Fin 8, (((sqPorts x).1 = 0 ∧ ((sqPorts y).1 = 1 ∨ (sqPorts y).1 = 2)) ∨
      ((sqPorts x).1 = 3 ∧ ((sqPorts y).1 = 1 ∨ (sqPorts y).1 = 2)) ∨
      ((sqPorts y).1 = 0 ∧ ((sqPorts x).1 = 1 ∨ (sqPorts x).1 = 2)) ∨
      ((sqPorts y).1 = 3 ∧ ((sqPorts x).1 = 1 ∨ (sqPorts x).1 = 2))) ∧ (sqPorts x).2 = (sqPorts y).2 ∨
      (sqPorts x).2 ≠ (sqPorts y).2 ∧ (sqPorts x).1 = (sqPorts y).1 ↔ squareGraph.Adj x y := by decide
  have h := hn x y
  tauto

lemma exterior_ne_new (A : SimpleGraph (P0Type n)) (w : V × Fin 2) (x : Fin 8) : ¬ (A.map (oldEmb e)).Adj w ((newEmb e) x) := by
  intro h
  obtain ⟨a,b,hab,ha,hb⟩ := (SimpleGraph.map_adj (oldEmb e) A w ((newEmb e) x)).1 h
  exact old_new_ne e b x hb

lemma new_graph_eq (hadj : ∀ a b, G.Adj (e a) (e b) ↔ ExpAdj G₀ u₁ v₁ u₂ v₂ a b)
    (hle : oldBase.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23) ≤ (G₀ □ (⊤ : SimpleGraph (Fin 2)))) : ((G₀ □ (⊤ : SimpleGraph (Fin 2))) \ oldBase.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).map (oldEmb e) ⊔ longBase.map (localEmb e (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)) = (G □ (⊤ : SimpleGraph (Fin 2))) := by
  ext u v
  rcases cover_emb e u with ⟨p,rfl⟩ | ⟨x,rfl⟩ <;> rcases cover_emb e v with ⟨q,rfl⟩ | ⟨y,rfl⟩
  · rw [SimpleGraph.sup_adj,SimpleGraph.map_adj_apply,map_long_old e (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23) p q,
        oldold G₀ G u₁ v₁ u₂ v₂ e h11 h22 h12 h13 h21 h23 hadj p q]
    rw [base_union,PrismChooseAlt.map_sup_graph]
    change (((G₀ □ (⊤ : SimpleGraph (Fin 2)))).Adj p q ∧ ¬((match0.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).Adj p q ∨ (rungGraph.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).Adj p q)) ∨ (rungGraph.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).Adj p q ↔ ((G₀ □ (⊤ : SimpleGraph (Fin 2)))).Adj p q ∧ ¬(match0.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).Adj p q
    have hsub : (rungGraph.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).Adj p q → ((G₀ □ (⊤ : SimpleGraph (Fin 2)))).Adj p q := fun h => Or.inr ((mapped_rungs u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23 p q h).symm)
    have hnot : (match0.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).Adj p q → ¬(rungGraph.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).Adj p q := by
      intro h h'; exact (mapped_rungs u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23 p q h').2 ((mapped_match u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23 p q).1 h).1
    tauto
  · rw [SimpleGraph.sup_adj,map_long_mix e (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23) p y,oldnew G₀ G u₁ v₁ u₂ v₂ e h11 h22 h12 h13 h21 h23 hadj p y]
    simp [exterior_ne_new e ((G₀ □ (⊤ : SimpleGraph (Fin 2))) \ oldBase.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)) ((oldEmb e) p) y]
  · rw [SimpleGraph.adj_comm (G := ((G₀ □ (⊤ : SimpleGraph (Fin 2))) \ oldBase.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).map (oldEmb e) ⊔ longBase.map (localEmb e (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23))),SimpleGraph.adj_comm (G := (G □ (⊤ : SimpleGraph (Fin 2))))]
    rw [SimpleGraph.sup_adj,map_long_mix e (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23) q x,oldnew G₀ G u₁ v₁ u₂ v₂ e h11 h22 h12 h13 h21 h23 hadj q x]
    simp [exterior_ne_new e ((G₀ □ (⊤ : SimpleGraph (Fin 2))) \ oldBase.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)) ((oldEmb e) q) x]
  · rw [SimpleGraph.sup_adj,map_long_new e (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23) x y,newnew G₀ G u₁ v₁ u₂ v₂ e hadj x y]
    simp [exterior_ne_new e ((G₀ □ (⊤ : SimpleGraph (Fin 2))) \ oldBase.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)) ((newEmb e) x) y]

lemma exterior_separate (u v : V × Fin 2) : ¬ ((((G₀ □ (⊤ : SimpleGraph (Fin 2))) \ oldBase.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)).map (oldEmb e)).Adj u v ∧ (longBase.map (localEmb e (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23))).Adj u v) := by
  rintro ⟨ha,hb⟩
  obtain ⟨p,q,hpq,rfl,rfl⟩ := (SimpleGraph.map_adj (oldEmb e) ((G₀ □ (⊤ : SimpleGraph (Fin 2))) \ oldBase.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23)) u v).1 ha
  have h := (map_long_old e (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23) p q).1 hb
  apply hpq.2
  rw [base_union,PrismChooseAlt.map_sup_graph]
  exact Or.inr h

end Exp
end PrismInterface
