import WordSwapRef
namespace SelectionProjection.Certificate

def wordSwapFastCheck (n m P Q S : ℕ) (embed : Array ℕ)
    (xs : List (Fin 16 × Fin 16)) : Bool :=
  let e := fun i=>embed[i]!%n
  xs.all (fun p=>decide (p.1<p.2)) &&
  allNat m (fun i=> S.testBit (e i) && decide (applyWordSwaps xs (e i)<m)) &&
  let A:=P &&& rectWord S S
  decide (A &&& permuteWord Q xs=A)

theorem wordSwapFastCheck_valid {n : ℕ} {P Q S : ℕ} {C : PackedCut}
    {xs : List (Fin 16 × Fin 16)} (hn : 0<n) (hm : 0<C.m) (h16 : n≤16)
    (hv : (C.unpack hn).valid)
    (h : wordSwapFastCheck n C.m P Q S C.embed xs=true) :
    fastRenameCheck ((C.unpack hn).induced (wordMatrix n P)) (wordMatrix C.m Q)
      (fun i=>⟨applyWordSwaps xs (C.embed[i.val]!%n)%C.m,Nat.mod_lt _ hm⟩)=true := by
  let f : Fin C.m→Fin C.m := fun i=>⟨applyWordSwaps xs (C.embed[i.val]!%n)%C.m,Nat.mod_lt _ hm⟩
  let e : Fin C.m→Fin n := (C.unpack hn).embed
  let e16 : Fin C.m→Fin 16 := fun i=>⟨(e i).val,(e i).isLt.trans_le h16⟩
  have h' := h
  simp only [wordSwapFastCheck,Bool.and_eq_true,List.all_eq_true,
    allNat_iff,decide_eq_true_eq] at h'
  obtain ⟨⟨horder,hmap⟩,hinc⟩:=h'
  have hval (i : Fin C.m) : (wordPerm xs (e16 i)).val=(f i).val := by
    change (wordPerm xs (e16 i)).val=applyWordSwaps xs (e16 i).val%C.m
    rw [←applyWordSwaps_eq]
    have hb : applyWordSwaps xs (e16 i).val<C.m := (hmap i).2
    exact (Nat.mod_eq_of_lt hb).symm
  have hi : Function.Injective f := by
    intro i j hij
    have he : wordPerm xs (e16 i)=wordPerm xs (e16 j) :=
      Fin.ext ((hval i).trans ((congrArg Fin.val hij).trans (hval j).symm))
    have hh := (wordPerm xs).injective he
    have hh' : (e i).val=(e j).val := congrArg (fun x : Fin 16=>x.val) hh
    exact ((C.unpack hn).toCut hv).embed_injective (Fin.ext hh')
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
      unfold wordMatrix at he ⊢
      rw [hval i,hval j] at he
      simpa using he
#print axioms wordSwapFastCheck_valid
end SelectionProjection.Certificate
