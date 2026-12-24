import WordRect
namespace SelectionProjection.Certificate

def applyWordSwaps : List (Fin 16 × Fin 16)→ℕ→ℕ
  | [],i=>i
  | (a,b)::xs,i=>applyWordSwaps xs (if i=a.val then b.val else if i=b.val then a.val else i)

theorem applyWordSwaps_eq (xs : List (Fin 16 × Fin 16)) (i : Fin 16) :
    applyWordSwaps xs i.val=(wordPerm xs i).val := by
  induction xs generalizing i with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    by_cases h:i=a
    · subst i
      simpa [applyWordSwaps,wordPerm] using ih b
    · by_cases hj:i=b
      · subst i
        have hn:b.val≠a.val := fun he=>h (Fin.ext he)
        simpa [applyWordSwaps,wordPerm,hn,h] using ih a
      · have ha:i.val≠a.val := fun he=>h (Fin.ext he)
        have hb:i.val≠b.val := fun he=>hj (Fin.ext he)
        simpa [applyWordSwaps,wordPerm,ha,hb,Equiv.swap_apply_of_ne_of_ne h hj] using ih i

/-- One relation-inclusion check on a packed matrix; no nested edge walk.
The same permutation can be reused to produce comparison coverage. -/
def wordSwapRefCheck (n m P Q S : ℕ) (embed perm : Array ℕ)
    (xs : List (Fin 16 × Fin 16)) : Bool :=
  let e := fun i=>embed[i]!%n
  let f := fun i=>perm[i]!%m
  let full := imageWordList (fun _=>true) f (List.range m)
  xs.all (fun p=>decide (p.1<p.2)) &&
  allNat m (fun i=>full.testBit i) &&
  allNat m (fun i=> S.testBit (e i) && decide (applyWordSwaps xs (e i)=f i)) &&
  let A:=P &&& rectWord S S
  decide (A &&& permuteWord Q xs=A)

theorem wordSwapRefCheck_valid {n : ℕ} {P Q S : ℕ} {C : PackedCut} {perm : Array ℕ}
    {xs : List (Fin 16 × Fin 16)} (hn : 0<n) (hm : 0<C.m)
    (h16 : n≤16) (hm16 : C.m≤16)
    (h : wordSwapRefCheck n C.m P Q S C.embed perm xs=true) :
    fastRenameCheck ((C.unpack hn).induced (wordMatrix n P)) (wordMatrix C.m Q)
      (fun i=>⟨perm[i.val]!%C.m,Nat.mod_lt _ hm⟩)=true := by
  let f : Fin C.m→Fin C.m := fun i=>⟨perm[i.val]!%C.m,Nat.mod_lt _ hm⟩
  let e : Fin C.m→Fin n := (C.unpack hn).embed
  let e16 : Fin C.m→Fin 16 := fun i=>⟨(e i).val,(e i).isLt.trans_le h16⟩
  have h' := h
  simp only [wordSwapRefCheck,Bool.and_eq_true,List.all_eq_true,
    allNat_iff,decide_eq_true_eq] at h'
  obtain ⟨⟨⟨horder,hfull⟩,hmap⟩,hinc⟩:=h'
  have hs : Function.Surjective f := by
    intro i
    obtain ⟨j,hj,_,he⟩ := imageWordList_preimage (hfull i)
    exact ⟨⟨j,List.mem_range.mp hj⟩,Fin.ext he⟩
  have hi:=Finite.injective_iff_surjective.mpr hs
  change fastRenameCheck ((C.unpack hn).induced (wordMatrix n P)) (wordMatrix C.m Q) f=true
  simp only [fastRenameCheck,Bool.and_eq_true,allFin_iff]
  constructor
  · intro i j
    by_cases hij:f i=f j
    · have he:=hi hij
      simp [he]
    · simp [hij]
  · intro i j
    cases hp:((C.unpack hn).induced (wordMatrix n P)) i j
    · simp
    · have hp' : P.testBit (16*(e16 i).val+(e16 j).val)=true := hp
      have hh : (P &&& rectWord S S).testBit (16*(e16 i).val+(e16 j).val)=true := by
        rw [Nat.testBit_and,rectWord_bit]
        have hSi : S.testBit (e16 i).val=true := (hmap i).1
        have hSj : S.testBit (e16 j).val=true := (hmap j).1
        simp [hp',hSi,hSj]
      have he := (and_eq_left_iff_bits _ _).mp hinc _ hh
      change wordMatrix 16 (permuteWord Q xs) (e16 i) (e16 j)=true at he
      rw [permuteWord_bit Q xs horder] at he
      have hi' : (wordPerm xs (e16 i)).val=(f i).val :=
        (applyWordSwaps_eq xs (e16 i)).symm.trans (hmap i).2
      have hj' : (wordPerm xs (e16 j)).val=(f j).val :=
        (applyWordSwaps_eq xs (e16 j)).symm.trans (hmap j).2
      unfold wordMatrix at he ⊢
      rw [hi',hj'] at he
      simpa using he
#print axioms wordSwapRefCheck_valid
end SelectionProjection.Certificate
