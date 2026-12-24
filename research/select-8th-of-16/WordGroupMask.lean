import GroupedFirst
import WordSwapFast
namespace SelectionProjection.Certificate

/-- Group coverage is represented by one packed word. The retained
comparison relation is hard after the permutation; the supplied extra
mask is checked separately from the renamed target. -/
def wordGroupMask (W Wrev S extra : ℕ) : ℕ :=
  ((W ||| Wrev) &&& rectWord S S) ||| extra

theorem wordGroupMask_bit (W Wrev S extra : ℕ) (i j : Fin 16) :
    (wordGroupMask W Wrev S extra).testBit (16*i.val+j.val)=
    (((wordMatrix 16 W i j || wordMatrix 16 Wrev i j) &&
      (S.testBit i.val && S.testBit j.val)) ||
      extra.testBit (16*i.val+j.val)) := by
  simp only [wordGroupMask,Nat.testBit_or,Nat.testBit_and,rectWord_bit,wordMatrix]

/-- Validate a group mask against the semantic local refutation rule.
This avoids rerunning the cut/embedding validation for each covered
first comparison. -/
theorem wordGroupMask_sound {n m : ℕ} {P : Matrix n} {C : CutData n m}
    {Q : Matrix m} {k b c W Wrev S extra : ℕ}
    (hn : n≤16) (hcut : projectionCheck P C k b c=true)
    (he : ∀ a d, rel (C.induced P) a d → rel Q a d)
    (hq : Hard Q (k-(maskSet n C.d).card) (b-c-1))
    (hs : ∀ i:Fin n, S.testBit i.val=true → ∃ j,C.keep i=some j)
    (hw : ∀ i j : Fin n, ∀ u v, C.keep i=some u → C.keep j=some v → 
      W.testBit (16*i.val+j.val)=Q u v ∧ Wrev.testBit (16*i.val+j.val)=Q v u)
    (hx : ∀ i j : Fin n, extra.testBit (16*i.val+j.val)=true → C.extraGuardB P i j=true)
    {i j : Fin n} (hne:i≠j)
    (h : (wordGroupMask W Wrev S extra).testBit (16*i.val+j.val)=true) :
    ∀ a t : Tree n, ¬ selectsWithin (.cmp i j a t) (rel P) k b := by
  let i' : Fin 16 := ⟨i.val,i.isLt.trans_le hn⟩
  let j' : Fin 16 := ⟨j.val,j.isLt.trans_le hn⟩
  have hh:=wordGroupMask_bit W Wrev S extra i' j'
  change (wordGroupMask W Wrev S extra).testBit (16*i.val+j.val)=
    (((W.testBit (16*i.val+j.val) || Wrev.testBit (16*i.val+j.val)) &&
      (S.testBit i.val && S.testBit j.val)) || extra.testBit (16*i.val+j.val)) at hh
  rw [hh] at h
  simp only [Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ⟨hcmp,hi,hj⟩|hx'
  · obtain ⟨u,hu⟩:=hs i hi
    obtain ⟨v,hv⟩:=hs j hj
    apply grouped_retained_first hcut hu hv he hq
    obtain ⟨ha,hb⟩:=hw i j u v hu hv
    simpa [ha,hb] using hcmp
  · exact grouped_extra_first hcut hne he hq (hx i j hx')

/-- The union itself can be checked as one bitset (not a list of
per-query checked references). -/
def unionGroupMasks : List ℕ → ℕ
  | []=>0
  | w::ws=>w ||| unionGroupMasks ws

theorem unionGroupMasks_has {ws : List ℕ} {i : ℕ}
    (h : (unionGroupMasks ws).testBit i=true) : ∃ w∈ws,w.testBit i=true := by
  induction ws with
  | nil => simp [unionGroupMasks] at h
  | cons w ws ih =>
    simp only [unionGroupMasks,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨w,List.mem_cons_self,h⟩
    · obtain ⟨v,hv,he⟩:=ih h
      exact ⟨v,List.mem_cons_of_mem _ hv,he⟩

#print axioms wordGroupMask_sound
#print axioms unionGroupMasks_has
end SelectionProjection.Certificate
