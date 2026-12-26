import PathDouble

namespace IsoCore
open LatinProlong PathDouble CycleSplice

structure Iso (A B : Type) where
  to : A→B
  inv : B→A
  left : ∀ a, inv (to a)=a
  right : ∀ b, to (inv b)=b

theorem toBij {A B : Type} (e : Iso A B) : Bij e.to := by
  refine ⟨?_,?_⟩
  · intro a b h
    rw [←e.left a,←e.left b,h]
  · intro b
    exact ⟨e.inv b,e.right b⟩

def symm {A B : Type} (e : Iso A B) : Iso B A :=
  ⟨e.inv,e.to,e.right,e.left⟩

theorem invBij {A B : Type} (e : Iso A B) : Bij e.inv := toBij (symm e)

def compose {A B C : Type} (e : Iso A B) (f : Iso B C) : Iso A C where
  to a := f.to (e.to a)
  inv c := e.inv (f.inv c)
  left a := by rw [f.left,e.left]
  right c := by rw [e.right,f.right]

noncomputable def ofBij {A B : Type} (f : A→B) (hf : Bij f) : Iso A B where
  to := f
  inv b := Classical.choose (hf.2 b)
  left a := hf.1 (Classical.choose_spec (hf.2 (f a)))
  right b := Classical.choose_spec (hf.2 b)

def conj {A B : Type} (e : Iso A B) (f : A→A) (b:B) : B := e.to (f (e.inv b))

theorem conjBij {A B : Type} (e : Iso A B) (f : A→A) (hf : Bij f) : Bij (conj e f) :=
  comp_bij (fun b => f (e.inv b)) e.to (comp_bij e.inv f (invBij e) hf) (toBij e)

def relabelRow {A B : Type} (e : Iso A B) (P : System A) (b:B) : List B :=
  (P.row (e.inv b)).map e.to

theorem relabelArc {A B : Type} (e : Iso A B) (P : System A) (a b c:B) :
    (a,b)∈chain (relabelRow e P c) ↔ (e.inv a,e.inv b)∈chain (P.row (e.inv c)) := by
  unfold relabelRow
  rw [chain_map]
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hm,he⟩ := List.mem_map.mp h
    have hx : x=e.inv a := by
      have H := congrArg Prod.fst he
      exact (toBij e).1 (H.trans (e.right a).symm)
    have hy : y=e.inv b := by
      have H := congrArg Prod.snd he
      exact (toBij e).1 (H.trans (e.right b).symm)
    rwa [hx,hy] at hm
  · intro h
    exact List.mem_map.mpr ⟨(e.inv a,e.inv b),h,by simp [e.right]⟩

def relabel {A B : Type} (e : Iso A B) (P : System A) : System B where
  row := relabelRow e P
  finish := conj e P.finish
  start_eq := by intro a; simp [relabelRow,List.head?_map,P.start_eq,e.right]
  finish_eq := by intro a; simp [conj,relabelRow,List.getLast?_map,P.finish_eq]
  nodup := fun a=>List.Pairwise.map e.to (fun _ _ h q=>h ((toBij e).1 q)) (P.nodup (e.inv a))
  full := by
    intro a b
    exact List.mem_map.mpr ⟨e.inv b,P.full (e.inv a) (e.inv b),e.right b⟩
  finish_bij := conjBij e _ P.finish_bij
  cover := by
    intro a b h
    have hne : e.inv a ≠ e.inv b := fun he => h ((invBij e).1 he)
    obtain ⟨c,hc,hu⟩ := unique_comp _ e.inv (P.cover _ _ hne) (invBij e)
    exact ⟨c,(relabelArc e P a b c).2 hc,fun d hd=>hu d ((relabelArc e P a b d).1 hd)⟩

def transportLatin {A B : Type} (e : Iso A B) (L : A→A→A) (a b:B) : B :=
  e.to (L (e.inv a) (e.inv b))

theorem transportLatin_valid {A B : Type} (e : Iso A B) (L:A→A→A) (hL:Latin L) :
    Latin (transportLatin e L) := by
  refine ⟨?_,?_⟩
  · intro a
    exact comp_bij (fun b => L (e.inv a) (e.inv b)) e.to (comp_bij e.inv (L (e.inv a)) (invBij e) (hL.1 (e.inv a))) (toBij e)
  · intro b
    exact comp_bij (fun a => L (e.inv a) (e.inv b)) e.to (comp_bij e.inv (fun a=>L a (e.inv b)) (invBij e) (hL.2 (e.inv b))) (toBij e)

theorem transport_transversal {A B : Type} (e : Iso A B) (L:A→A→A) (t:A→A)
    (ht : Bij (fun a=>L a (t a))) : Bij (fun b=>transportLatin e L b (conj e t b)) := by
  have E : (fun b=>transportLatin e L b (conj e t b)) = conj e (fun a=>L a (t a)) := by
    funext b; simp [transportLatin,conj,e.left]
  rw [E]
  exact conjBij e _ ht

def optionFin (n : Nat) : Iso (Option (Fin n)) (Fin (n+1)) where
  to a := match a with
    | none => ⟨n,by omega⟩
    | some i => ⟨i.val,by have h:=i.isLt; omega⟩
  inv i := if h:i.val<n then some ⟨i.val,h⟩ else none
  left a := by
    cases a with
    | none => simp
    | some i => simp [i.isLt]
  right i := by
    by_cases h : i.val<n
    · simp [h]
    · simp [h]
      apply Fin.ext
      change n = i.val
      have H:=i.isLt
      omega

def sumFin (n m : Nat) : Iso (Sum (Fin n) (Fin m)) (Fin (n+m)) where
  to a := match a with
    | .inl i => ⟨i.val,by have h:=i.isLt; omega⟩
    | .inr i => ⟨n+i.val,by have h:=i.isLt; omega⟩
  inv i := if h:i.val<n then .inl ⟨i.val,h⟩ else .inr ⟨i.val-n,by have H:=i.isLt; omega⟩
  left a := by
    cases a with
    | inl i => simp [i.isLt]
    | inr i =>
      have H : ¬ n+i.val<n := by omega
      simp [H]
  right i := by
    by_cases h : i.val<n
    · simp [h]
    · simp [h]
      apply Fin.ext
      change n+(i.val-n)=i.val
      omega

end IsoCore

#print axioms IsoCore.relabel
#print axioms IsoCore.transport_transversal
#print axioms IsoCore.sumFin
