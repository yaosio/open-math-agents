import ChainSigns
import PortLayout
import Mathlib.Tactic

namespace OrthWiring
open Equiv ContractChains PortFactors
abbrev Ports (n m : Nat) := Port n ⊕ (Fin m × Bool)
variable {n m : Nat}
def block : Ports n m → Fin n ⊕ Fin m
  | .inl x => .inl x.1
  | .inr x => .inr x.1

/-- Complete a partial interblock matching by duplicating all ports; an
unmatched original port is paired with its duplicate. Degree-two blocks
have two ports, six-clique blocks six. -/
def complete (M : Perm (Ports n m)) (hm : Function.Involutive M) :
    Perm (Ports n m × Bool) :=
  let F := fun x : Ports n m × Bool => if M x.1 = x.1 then (x.1,!x.2) else (M x.1,x.2)
  have inv : Function.Involutive F := by
    rintro ⟨x,b⟩
    by_cases eq : M x = x
    · simp [F,eq]
    · have ne : M (M x) ≠ M x := by rw [hm x]; exact Ne.symm eq
      simp [F,eq,Ne.symm eq,hm x]
  ⟨F,F,inv,inv⟩

lemma complete_inv (M : Perm (Ports n m)) (hm : Function.Involutive M) :
    Function.Involutive (complete M hm) := (complete M hm).left_inv
lemma complete_free (M : Perm (Ports n m)) (hm : Function.Involutive M) (x : Ports n m × Bool) :
    complete M hm x ≠ x := by
  rcases x with ⟨x,b⟩
  by_cases h : M x = x <;> cases b <;> simp [complete,h]
lemma complete_apply (M : Perm (Ports n m)) (hm : Function.Involutive M)
    (x : Ports n m) (b : Bool) (h : M x ≠ x) :
    complete M hm (x,b) = (M x,b) := by simp [complete,h]

/-- Local pairing fixes all K6 ports and swaps the two K7-e ports. -/
def J : Perm (Ports n m × Bool) :=
  let f : Ports n m × Bool → Ports n m × Bool := fun x =>
    (match x.1 with | .inl a => .inl a | .inr a => .inr (a.1,!a.2), x.2)
  have inv : Function.Involutive f := by
    rintro ⟨x,b⟩
    cases x with
    | inl x => rfl
    | inr x => rcases x with ⟨v,s⟩; cases s <;> rfl
  ⟨f,f,inv,inv⟩

lemma Jinv : Function.Involutive (J (n:=n) (m:=m)) := J.left_inv
lemma Jleft (a : Port n) (b : Bool) : J ((Sum.inl a : Ports n m),b) = (.inl a,b) := by rfl
lemma Jright (a : Fin m) (t b : Bool) :
    J ((Sum.inr (a,t) : Ports n m),b) = (.inr (a,!t),b) := by rfl
lemma Jright_ne (a : Fin m) (t b : Bool) :
    J ((Sum.inr (a,t) : Ports n m),b) ≠ (.inr (a,t),b) := by cases t <;> simp [J]

set_option maxHeartbeats 2000000 in
/-- Wire an arbitrary partial matching of clique ports. The output is
entirely combinatorial: signed terminal keys, a six-slot factor assignment,
and vertical block order. No drawing hypothesized. -/
theorem wire (M : Perm (Ports n m)) (hm : Function.Involutive M)
    (external : ∀ x, M x ≠ x → block (M x) ≠ block x) :
    ∃ (X : Ports n m → Int) (sign : Ports n m → Bool)
      (c : Port n → Fin 3) (out : Port n → Bool)
      (level : Fin n ⊕ Fin m → Nat),
      Function.Injective level ∧
      (∀ x, X (M x) = X x) ∧
      (∀ x y, X x = X y → x = y ∨ x = M y) ∧
      (∀ x y, X x < X y → X x+30 ≤ X y) ∧
      (∀ x y : Port n, x.1 = y.1 → c x = c y → out x = out y → x = y) ∧
      (∀ x y : Port n, x.1 = y.1 → OrthSlot.group (c x) < OrthSlot.group (c y) → X (.inl x) < X (.inl y)) ∧
      (∀ x y : Port n, x.1 = y.1 → OrthSlot.group (c x) = OrthSlot.group (c y) →
        sign (.inl x) = false → sign (.inl y)=true → X (.inl x) < X (.inl y)) ∧
      (∀ x y : Port n, x.1 = y.1 → c x = c y → out x ≠ out y → sign (.inl x) ≠ sign (.inl y)) ∧
      (∀ v, sign (.inr (v,true)) = sign (.inr (v,false))) ∧
      (∀ x, M x ≠ x → sign x = true → sign (M x) = false → level (block x) < level (block (M x))) := by
  classical
  let D := Ports n m × Bool
  let A : Perm D := J
  let C : Perm D := complete M hm
  obtain ⟨B,len,bi,bf,ret,extsign⟩ := ChainSigns.extend A C Jinv (complete_inv M hm) (complete_free M hm)
  let N := Fintype.card (Fin n × Bool)
  let e : Fin n × Bool ≃ Fin N := Fintype.equivFin _
  let endMap (a : Port N) : Ends A :=
    ⟨(.inl ((e.symm a.1).1,a.2), (e.symm a.1).2), rfl⟩
  have einj : Function.Injective endMap := by
    intro a b eq
    have h := congrArg Subtype.val eq
    have h1 := congrArg (fun x : D => x.2) h
    have h2 := congrArg (fun x : D => x.1) h
    change Sum.inl ((e.symm a.1).1,a.2) = Sum.inl ((e.symm b.1).1,b.2) at h2
    have h2 := Sum.inl.inj h2
    have h3 : e.symm a.1 = e.symm b.1 := Prod.ext (congrArg (fun x : Port n => x.1) h2) h1
    exact Prod.ext (e.symm.injective h3) (congrArg (fun x : Port n => x.2) h2)
  have esurj : Function.Surjective endMap := by
    rintro ⟨⟨a,b⟩,h⟩
    cases a with
    | inl a =>
      refine ⟨(e (a.1,b),a.2),?_⟩
      apply Subtype.ext
      simp [endMap]
    | inr a =>
      exact False.elim (Jright_ne a.1 a.2 b h)
  let E : Port N ≃ Ends A := Equiv.ofBijective endMap ⟨einj,esurj⟩
  let Q : Perm (Port N) := E.trans (B.trans E.symm)
  have qi : Function.Involutive Q := by
    intro x
    simp [Q,bi (E x)]
  have qf (x : Port N) : Q x ≠ x := by
    intro h
    exact bf (E x) (by have eq := congrArg E h; simpa [Q] using eq)
  obtain ⟨c,out,sg,key,flip,uniq,grp,ord,keyuniq,keyeq,face,opposite⟩ := PortLayout.layout Q qi qf
  let sig (x : Ends A) := sg (E.symm x)
  obtain ⟨s,sterm,sJ,sC,snear,direct⟩ := extsign sig
  let portOf (x : Port n) (b : Bool) : Port N := (e (x.1,b),x.2)
  have E_port (x : Port n) (b : Bool) : (E (portOf x b) : D) = (.inl x,b)  := by
    change (endMap (portOf x b) : D) = _
    simp [endMap,portOf]
  have s_port (x : Port n) (b : Bool) : s (.inl x,b) = sg (portOf x b) := by
    have h := sterm (E (portOf x b))
    change s (E (portOf x b) : D) = sg (E.symm (E (portOf x b))) at h
    simpa [E_port] using h
  have directQ (x y : Port N) (h : C (E x) = (E y : D)) : Q x = y := by
    have hfix : A (C (E x)) = C (E x) := by rw [h]; exact (E y).property
    apply E.injective
    apply Subtype.ext
    have qe : E (Q x) = B (E x) := by simp [Q]
    rw [qe,direct (E x) hfix,h]
  have directDiff (x y : Port N) (h : C (E x) = (E y : D)) : x.1 ≠ y.1 := by
    obtain ⟨i,a⟩ := x
    obtain ⟨j,b⟩ := y
    intro eq
    change i = j at eq
    subst j
    let v := (e.symm i).1
    let copy := (e.symm i).2
    change C (.inl (v,a),copy) = (.inl (v,b),copy) at h
    by_cases hM : M (.inl (v,a)) = .inl (v,a)
    · have h' := congrArg Prod.snd h
      have hh : C (.inl (v,a),copy) = (.inl (v,a),!copy) := by simp [C,complete,hM]
      rw [hh] at h'
      change (!copy) = copy at h'
      cases hc : copy <;> simp [hc] at h'
    · have eq' := congrArg Prod.fst (show C (.inl (v,a),copy) = (.inl (v,b),copy) from h)
      rw [show C (.inl (v,a),copy) = (M (.inl (v,a)),copy) from complete_apply M hm _ _ hM] at eq'
      change M (.inl (v,a)) = .inl (v,b) at eq'
      have ex := external _ hM
      rw [eq'] at ex
      exact ex rfl
  let nominal (x : D) : Int := if h : A x = x then key (E.symm ⟨x,h⟩)
    else if h : A (C x) = C x then key (E.symm ⟨C x,h⟩) else 0
  have nominal_end (x : Port N) : nominal (E x) = key x := by simp [nominal,(E x).property]
  have nominal_eq (x : D) : nominal (C x) = nominal x := by
    have ci : C (C x) = x := complete_inv M hm x
    by_cases a : A x = x <;> by_cases b : A (C x) = C x
    · let u := E.symm ⟨x,a⟩
      let v := E.symm ⟨C x,b⟩
      have h : C (E u) = (E v : D) := by simp [u,v]
      have q := directQ u v h
      have ne := directDiff u v h
      have k := keyeq u (by rwa [q])
      rw [q] at k
      simpa [nominal,a,b,u,v] using k.symm
    · simp [nominal,a,b,ci]
    · simp [nominal,a,b,ci]
    · simp [nominal,a,b,ci]
  let idx : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let id (x : D) : Int := min ((idx x).val : Int) ((idx (C x)).val : Int)
  have id_eq (x : D) : id (C x) = id x := by
    have ci : C (C x) = x := complete_inv M hm x
    simp only [id,ci,min_comm]
  have id_bound (x : D) : 0 ≤ id x ∧ id x < Fintype.card D := by
    have a := (idx x).isLt
    have b := (idx (C x)).isLt
    unfold id
    omega
  have id_inj {x y : D} (h : id x = id y) : x=y ∨ x=C y := by
    unfold id at h
    have ci := complete_inv M hm
    rcases min_choice ((idx x).val : Int) ((idx (C x)).val : Int) with a|a <;>
      rcases min_choice ((idx y).val : Int) ((idx (C y)).val : Int) with b|b
    all_goals rw [a,b] at h
    all_goals have h' := idx.injective (Fin.ext (Int.ofNat.inj h))
    · exact Or.inl h'
    · exact Or.inr h'
    · exact Or.inr (by rw [← h',ci])
    · exact Or.inl (C.injective h')
  let code (x : D) : Int := (Fintype.card D+1)*nominal x+id x
  have code_eq (x : D) : code (C x) = code x := by simp [code,nominal_eq,id_eq]
  have code_lt {x y : D} (h : nominal x < nominal y) : code x < code y := by
    have a := id_bound x
    have b := id_bound y
    have q : ((Fintype.card D : Int)+1)*(nominal x+1) ≤
        ((Fintype.card D : Int)+1)*nominal y := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    rw [mul_add,mul_one] at q
    change ((Fintype.card D : Int)+1)*nominal x+id x < ((Fintype.card D : Int)+1)*nominal y+id y
    omega
  have code_inj {x y : D} (h : code x = code y) : x=y ∨ x=C y := by
    rcases lt_trichotomy (nominal x) (nominal y) with a|a|a
    · exact False.elim ((code_lt a).ne h)
    · apply id_inj
      change ((Fintype.card D : Int)+1)*nominal x+id x = ((Fintype.card D : Int)+1)*nominal y+id y at h
      rw [a] at h
      omega
    · exact False.elim ((code_lt a).ne h.symm)
  let X (x : Ports n m) := 30*code (x,false)
  let sign (x : Ports n m) := s (x,false)
  let level : Fin n ⊕ Fin m → Nat := fun v =>
    match v with
    | .inl a => m+(e (a,false)).val
    | .inr b => b.val
  have lev_inj : Function.Injective level := by
    intro a b eq
    cases a <;> cases b
    · congr 1
      exact congrArg Prod.fst (e.injective (Fin.ext (Nat.add_left_cancel eq)))
    · rename_i x y
      have hy := y.isLt
      change m+(e (x,false)).val = y.val at eq
      omega
    · rename_i x y
      have hx := x.isLt
      change x.val = m+(e (y,false)).val at eq
      omega
    · congr 1
      exact Fin.ext eq
  refine ⟨X,sign,fun x => c (portOf x false), fun x => out (portOf x false),level,lev_inj,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    by_cases h : M x = x
    · rw [h]
    · have q := code_eq (x,false)
      change code (C (x,false)) = code (x,false) at q
      rw [complete_apply M hm x false h] at q
      change 30*code (M x,false) = 30*code (x,false)
      rw [q]
  · intro x y h
    have q : code (x,false) = code (y,false) := by change 30*code (x,false) = 30*code (y,false) at h; omega
    rcases code_inj q with a|a
    · exact Or.inl (congrArg Prod.fst a)
    · by_cases hy : M y = y
      · exact Or.inl (by have b := congrArg Prod.fst a; simpa [C,complete,hy] using b)
      · exact Or.inr (by rw [show C (y,false) = (M y,false) from complete_apply M hm y false hy] at a; exact congrArg Prod.fst a)
  · intro x y h
    change 30*code (x,false) < 30*code (y,false) at h
    change 30*code (x,false)+30 ≤ 30*code (y,false)
    omega
  · intro x y v cc oo
    have hv : (portOf x false).1 = (portOf y false).1 := by simp [portOf,v]
    exact Prod.ext v (congrArg (fun x : Port N => x.2) (uniq _ _ hv cc oo))
  · intro x y v h
    have hv : (portOf x false).1 = (portOf y false).1 := by simp [portOf,v]
    have q := grp _ _ hv h
    apply mul_lt_mul_of_pos_left _ (by decide : (0:Int)<30)
    apply code_lt
    rw [← E_port x false,← E_port y false,nominal_end,nominal_end]
    exact q
  · intro x y v h nx py
    have hv : (portOf x false).1 = (portOf y false).1 := by simp [portOf,v]
    have q := ord _ _ hv h (by simpa [sign,s_port] using nx) (by simpa [sign,s_port] using py)
    apply mul_lt_mul_of_pos_left _ (by decide : (0:Int)<30)
    apply code_lt
    rw [← E_port x false,← E_port y false,nominal_end,nominal_end]
    exact q
  · intro x y v cc oo
    have hv : (portOf x false).1 = (portOf y false).1 := by simp [portOf,v]
    simpa [sign,s_port] using opposite _ _ hv cc oo
  · intro v
    have q := sJ (Sum.inr (v,false),false) (Jright_ne v false false)
    change s (Sum.inr (v,true),false) = s (Sum.inr (v,false),false) at q
    exact q
  · intro x hx pos neg
    have stepC : C (x,false) = (M x,false) := complete_apply M hm x false hx
    generalize hmval : M x = y at *
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have q : C (E (portOf x false)) = (E (portOf y false) : D) := by rw [E_port,E_port,stepC]
        have dq := directQ _ _ q
        have df := directDiff _ _ q
        have h1 : sg (portOf x false) = true := by simpa [sign,s_port] using pos
        have h2 : sg (Q (portOf x false)) = false := by simpa [dq,sign,s_port] using neg
        have le := face _ h1 h2
        rw [dq] at le
        have lt := lt_of_le_of_ne le df
        change m+(e (x.1,false)).val < m+(e (y.1,false)).val
        exact Nat.add_lt_add_left lt m
      | inr y =>
        have q := snear (E (portOf x false)) (by rw [E_port,stepC]; exact Jright_ne y.1 y.2 false)
          (by rwa [E_port] )
        rw [E_port,stepC] at q
        exact False.elim (Bool.noConfusion (neg.symm.trans q))
    | inr x =>
      cases y with
      | inl y =>
        change x.1.val < m+(e (y.1,false)).val
        have t := x.1.isLt
        omega
      | inr y =>
        have q := sC (Sum.inr x,false) (Jright_ne x.1 x.2 false)
          (by rw [stepC]; exact Jright_ne y.1 y.2 false)
        rw [stepC] at q
        exact False.elim (Bool.noConfusion (neg.symm.trans (q.trans pos)))

#print axioms wire
end OrthWiring
