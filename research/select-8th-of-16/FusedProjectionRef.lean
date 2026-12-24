import BlockGeneralReference
namespace SelectionProjection.Certificate
open Finset
/-- Fuse induced subposet, optional reversal, and vertex renaming.
No intermediate row matrix is allocated or reduced by the checker. -/
def fusedRenameCheck (n m : ℕ) (P Q embed perm : Array ℕ) (rev : Bool) : Bool :=
  let e := fun i => embed[i]!%n
  let f := fun i => perm[i]!%m
  let js := List.range m
  let full := imageWordList (fun _ => true) f js
  allNat m (fun i => full.testBit i) &&
  allNat m (fun i =>
    let a := imageWordList (fun j =>
      if rev then (P[e j]!).testBit (e i) else (P[e i]!).testBit (e j)) f js
    decide (a &&& Q[f i]! = a))

theorem fusedRenameCheck_valid {n : ℕ} {P Q : Array ℕ} {C : PackedCut}
    {perm : Array ℕ} {rev : Bool} (hn : 0<n) (hm : 0<C.m)
    (h : fusedRenameCheck n C.m P Q C.embed perm rev=true) :
    fastRenameCheck
      (if rev then dual ((C.unpack hn).induced (decode n P)) else (C.unpack hn).induced (decode n P))
      (decode C.m Q) (fun i => ⟨perm[i.val]!%C.m,Nat.mod_lt _ hm⟩) = true := by
  let f : Fin C.m → Fin C.m := fun i => ⟨perm[i.val]!%C.m,Nat.mod_lt _ hm⟩
  let A := if rev then dual ((C.unpack hn).induced (decode n P)) else (C.unpack hn).induced (decode n P)
  simp only [fusedRenameCheck,Bool.and_eq_true,allNat_iff,decide_eq_true_eq] at h
  have hs : Function.Surjective f := by
    intro i
    obtain ⟨j,hj,_,he⟩ := imageWordList_preimage (h.1 i)
    exact ⟨⟨j,List.mem_range.mp hj⟩,Fin.ext he⟩
  have hi := Finite.injective_iff_surjective.mpr hs
  change fastRenameCheck A (decode C.m Q) f = true
  simp only [fastRenameCheck,Bool.and_eq_true,allFin_iff]
  constructor
  · intro i j
    by_cases hij : f i=f j
    · have he := hi hij
      simp [he]
    · simp [hij]
  · intro i j
    cases hp : A i j
    · simp [hp]
    · have hj : j.val ∈ List.range C.m := List.mem_range.mpr j.isLt
      have hb : (if rev then (P[C.embed[j.val]!%n]!).testBit (C.embed[i.val]!%n)
          else (P[C.embed[i.val]!%n]!).testBit (C.embed[j.val]!%n)) = true := by
        cases rev <;> simpa [A,dual,CutData.induced,PackedCut.unpack,decode] using hp
      have hh := imageWordList_has (sel:=fun z => if rev then (P[C.embed[z]!%n]!).testBit (C.embed[i.val]!%n) else (P[C.embed[i.val]!%n]!).testBit (C.embed[z]!%n)) (f:=fun z=>perm[z]!%C.m) hj hb
      have hw := (and_eq_left_iff_bits _ _).mp (h.2 i) (f j).val hh
      simp only [hp,Bool.not_true,Bool.false_or]
      exact hw

def fusedProjectedRefCheckL (lookup : ClaimLookup) (n : ℕ) (P : Array ℕ)
    (k b : ℕ) (R : GeneralRef) : Bool :=
  match R.cut,lookup R.index with
  | some C,some q =>
    if hn : 0<n then
      let j:=k-(maskSet n C.d).card
      blockProjectionCheck P (C.unpack hn) k b R.charge &&
      decide (0<C.m ∧ q.n=C.m ∧ j<C.m ∧
        q.k=(if R.reverse then C.m-1-j else j) ∧ b-R.charge≤q.b) &&
      fusedRenameCheck n C.m P q.rows C.embed R.permutation R.reverse
    else false
  | _,_ => natReverseRefCheckL lookup n P k b R

theorem fusedProjectedRefCheckL_sound {lookup : ClaimLookup} {n : ℕ} {P : Array ℕ}
    {k b : ℕ} {R : GeneralRef} (hp : LookupSound lookup)
    (h : fusedProjectedRefCheckL lookup n P k b R=true) : Hard (decode n P) k b := by
  unfold fusedProjectedRefCheckL at h
  split at h
  · rename_i C q hc hq
    split at h
    · rename_i hn
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨hv,hm,hqn,hj,hqk,hb⟩,hr⟩ := h
      apply blockProjectionCheck_sound hv
      change Hard ((C.unpack hn).induced (decode n P)) (k-(maskSet n C.d).card) (b-R.charge)
      have hh:=hp R.index q hq
      have hr' := fusedRenameCheck_valid hn hm hr
      have hw : Hard (decode C.m q.rows)
          (if R.reverse then C.m-1-(k-(maskSet n C.d).card) else k-(maskSet n C.d).card)
          (b-R.charge) := by
        cases q with
        | mk m j w rows =>
          dsimp at hqn hqk hb hh ⊢
          subst m; subst j
          exact budget_weaken hb hh
      have ht := fastRenameCheck_sound hr' hw
      cases he:R.reverse
      · simpa [he] using ht
      · apply dual_sound hj
        simpa [he] using ht
    · contradiction
  · exact natReverseRefCheckL_sound hp h
#print axioms fusedProjectedRefCheckL_sound
end SelectionProjection.Certificate
