import BenesRef
namespace SelectionProjection.Certificate

theorem stageSet_bit {S d : ℕ} (h:stageValid S d) (w : ℕ) (i : Fin 16) :
    (swapMasked w S d).testBit i.val=w.testBit (stageMap S d i.val) := by
  rw [swapMasked_bit]
  · unfold stageMap
    by_cases ha:S.testBit i.val=true
    · simp [ha,Nat.add_comm]
    · by_cases hb:(S<<<d).testBit i.val=true
      · simp only [ha,Bool.false_eq_true,if_false,hb,if_true]
      · simp only [ha,Bool.false_eq_true,if_false,hb]
  · intro ⟨ha,hb⟩
    have hh:=(and_eq_zero_iff_bits _ _).mp h.2.2.1 _ ha
    rw [hh] at hb
    contradiction

def routeSet (w : ℕ) : Route → ℕ
  | []=>w
  | (d,S)::xs=>routeSet (swapMasked w S d) xs

theorem routeSet_has (rs : Route) (h:∀ p∈rs,stageValid p.2 p.1)
    (w : ℕ) (i : Fin 16) (hi:w.testBit i.val=true) :
    (routeSet w rs).testBit (routeMap rs i.val)=true := by
  induction rs generalizing w i with
  | nil => exact hi
  | cons p rs ih =>
    rcases p with ⟨d,S⟩
    have hs:=h (d,S) List.mem_cons_self
    let j:=stagePerm hs i
    have hj:(swapMasked w S d).testBit j.val=true := by
      rw [stageSet_bit hs]
      change w.testBit (stageMap S d (stageMap S d i.val))=true
      rw [stageMap_involutive hs]
      exact hi
    exact ih (fun p hp=>h p (List.mem_cons_of_mem _ hp)) _ j hj

theorem routeSet_range {rs : Route} {w m : ℕ}
    (h:∀ p∈rs,stageValid p.2 p.1)
    (hr : routeSet w rs &&& (2^m-1)=routeSet w rs)
    (i : Fin 16) (hi:w.testBit i.val=true) :
    routeMap rs i.val<m := by
  have hb:=routeSet_has rs h w i hi
  have hh:=(and_eq_left_iff_bits _ _).mp hr _ hb
  simpa only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using hh

/-- Replace per-vertex permutation range checks by one set-image check. -/
def benesSetRefCheck (n m P Q S : ℕ) (embed : Array ℕ) (xs : Route) : Bool :=
  let e:=fun i=>embed[i]!%n
  xs.all (fun p=>decide (stageValid p.2 p.1)) &&
  allNat m (fun i=>S.testBit (e i)) &&
  decide (routeSet S xs &&& (2^m-1)=routeSet S xs) &&
  let A:=P&&&rectWord S S
  decide (A&&&routeWord Q xs=A)

theorem benesSetRefCheck_valid {n : ℕ} {P Q S : ℕ} {C : PackedCut} {xs : Route}
    (hn : 0<n) (hm : 0<C.m) (h16 : n≤16) (hv : (C.unpack hn).valid)
    (h : benesSetRefCheck n C.m P Q S C.embed xs=true) :
    fastRenameCheck ((C.unpack hn).induced (wordMatrix n P)) (wordMatrix C.m Q)
      (fun i=>⟨routeMap xs (C.embed[i.val]!%n)%C.m,Nat.mod_lt _ hm⟩)=true := by
  apply benesRefCheck_valid hn hm h16 hv
  simp only [benesSetRefCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,allNat_iff] at h
  obtain ⟨⟨⟨hs,he⟩,hr⟩,hinc⟩:=h
  simp only [benesRefCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,allNat_iff]
  refine ⟨⟨hs,?_⟩,hinc⟩
  intro i
  let j : Fin 16 := ⟨C.embed[i.val]!%n,(Nat.mod_lt _ hn).trans_le h16⟩
  exact ⟨he i,routeSet_range hs hr j (he i)⟩

#print axioms benesSetRefCheck_valid
end SelectionProjection.Certificate
