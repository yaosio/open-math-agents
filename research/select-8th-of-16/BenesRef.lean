import BenesStage
namespace SelectionProjection.Certificate

abbrev Route := List (ℕ × ℕ) -- (stride, low switches)

def routeMap : Route→ℕ→ℕ
  | [],i=>i
  | (d,S)::xs,i=>routeMap xs (stageMap S d i)

def routeWord (w : ℕ) : Route→ℕ
  | []=>w
  | (d,S)::xs=>benesStage (routeWord w xs) S d

theorem routeMap_bound (xs : Route) (h : ∀ p∈xs,stageValid p.2 p.1) (i : Fin 16) :
    routeMap xs i.val<16 := by
  induction xs generalizing i with
  | nil => exact i.isLt
  | cons p xs ih =>
    exact ih (fun v hv=>h v (List.mem_cons_of_mem _ hv)) (stagePerm (h p List.mem_cons_self) i)

theorem routeMap_inj (xs : Route) (h : ∀ p∈xs,stageValid p.2 p.1)
    (i j : Fin 16) (he : routeMap xs i.val=routeMap xs j.val) : i=j := by
  induction xs generalizing i j with
  | nil => exact Fin.ext he
  | cons p xs ih =>
    apply (stagePerm (h p List.mem_cons_self)).injective
    exact ih (fun v hv=>h v (List.mem_cons_of_mem _ hv)) _ _ he

theorem routeWord_bit (w : ℕ) (xs : Route)
    (h : ∀ p∈xs,stageValid p.2 p.1) (i j : Fin 16) :
    wordMatrix 16 (routeWord w xs) i j=
      w.testBit (16*routeMap xs i.val+routeMap xs j.val) := by
  induction xs generalizing i j with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨d,S⟩
    rw [routeWord,benesStage_bit (h _ List.mem_cons_self),
      ih (fun p hp=>h p (List.mem_cons_of_mem _ hp))]
    rfl

def benesRefCheck (n m P Q S : ℕ) (embed : Array ℕ) (xs : Route) : Bool :=
  let e:=fun i=>embed[i]!%n
  xs.all (fun p=>decide (stageValid p.2 p.1)) &&
  allNat m (fun i=> S.testBit (e i) && decide (routeMap xs (e i)<m)) &&
  let A:=P &&& rectWord S S
  decide (A &&& routeWord Q xs=A)

theorem benesRefCheck_valid {n : ℕ} {P Q S : ℕ} {C : PackedCut} {xs : Route}
    (hn : 0<n) (hm : 0<C.m) (h16 : n≤16) (hv : (C.unpack hn).valid)
    (h : benesRefCheck n C.m P Q S C.embed xs=true) :
    fastRenameCheck ((C.unpack hn).induced (wordMatrix n P)) (wordMatrix C.m Q)
      (fun i=>⟨routeMap xs (C.embed[i.val]!%n)%C.m,Nat.mod_lt _ hm⟩)=true := by
  let f : Fin C.m→Fin C.m := fun i=>⟨routeMap xs (C.embed[i.val]!%n)%C.m,Nat.mod_lt _ hm⟩
  let e : Fin C.m→Fin n := (C.unpack hn).embed
  let e16 : Fin C.m→Fin 16 := fun i=>⟨(e i).val,(e i).isLt.trans_le h16⟩
  simp only [benesRefCheck,Bool.and_eq_true,List.all_eq_true,allNat_iff,decide_eq_true_eq] at h
  obtain ⟨⟨horder,hmap⟩,hinc⟩:=h
  have hval (i : Fin C.m) : routeMap xs (e16 i).val=(f i).val := by
    change routeMap xs (e16 i).val=routeMap xs (e16 i).val%C.m
    have hb : routeMap xs (e16 i).val<C.m := (hmap i).2
    exact (Nat.mod_eq_of_lt hb).symm
  have hi : Function.Injective f := by
    intro i j hij
    have he := routeMap_inj xs horder (e16 i) (e16 j)
      ((hval i).trans ((congrArg Fin.val hij).trans (hval j).symm))
    have hh : (e i).val=(e j).val := congrArg (fun x : Fin 16=>x.val) he
    exact ((C.unpack hn).toCut hv).embed_injective (Fin.ext hh)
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
      change wordMatrix 16 (routeWord Q xs) (e16 i) (e16 j)=true at he
      rw [routeWord_bit Q xs horder,hval i,hval j] at he
      simpa [wordMatrix] using he
#print axioms benesRefCheck_valid
end SelectionProjection.Certificate
