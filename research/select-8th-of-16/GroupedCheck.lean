import GroupedFirst
namespace SelectionProjection.Certificate
open Finset
structure GroupSpec where
  cut : PackedCut
  charge : ℕ
  ref : GeneralRef

/-- Cached group validation is independent of the first query.
A group is a cut and a single embedding into a previously proven hard
state; its complete coverage is tested cheaply below. -/
def groupCheck (lookup : ClaimLookup) (n : ℕ) (P : Array ℕ) (k b : ℕ)
    (G : GroupSpec) : Bool :=
  if hn : 0<n then
    let C:=G.cut
    let K:=C.unpack hn
    let j:=k-(maskSet n C.d).card
    match lookup G.ref.index with
    | none => false
    | some q =>
      linearProjectionCheck (decode n P) K k b G.charge &&
      decide (0<C.m ∧ q.n=C.m ∧ j<C.m ∧
        q.k=(if G.ref.reverse then C.m-1-j else j) ∧ b-G.charge-1≤q.b) &&
      fusedRenameCheck n C.m P q.rows C.embed G.ref.permutation G.ref.reverse
  else false

def groupCovers {n : ℕ} (lookup : ClaimLookup) (P : Array ℕ)
    (i j : Fin n) (G : GroupSpec) : Bool :=
  if hn : 0<n then
    let C:=G.cut
    let K:=C.unpack hn
    match K.keep i,K.keep j with
    | some u,some v =>
      match lookup G.ref.index with
      | none => false
      | some q =>
        let a:=G.ref.permutation[u.val]!%C.m
        let d:=G.ref.permutation[v.val]!%C.m
        q.rows[a]!.testBit d || q.rows[d]!.testBit a
    | _,_ => K.extraGuardB (decode n P) i j
  else false

theorem groupCovers_sound {n : ℕ} {lookup : ClaimLookup} {P : Array ℕ}
    {k b : ℕ} {G : GroupSpec} {i j : Fin n}
    (hp : LookupSound lookup) (hne : i≠j)
    (hg : groupCheck lookup n P k b G=true)
    (hc : groupCovers lookup P i j G=true) :
    ∀ a t : Tree n, ¬ selectsWithin (.cmp i j a t) (rel (decode n P)) k b := by
  unfold groupCheck at hg
  split at hg
  · rename_i hn
    simp only at hg
    cases hq : lookup G.ref.index with
    | none => simp [hq] at hg
    | some q =>
      simp only [hq,Bool.and_eq_true,decide_eq_true_eq] at hg
      obtain ⟨⟨hv,hm,hqn,hj,hqk,hb⟩,hr⟩ := hg
      let C:=G.cut
      let K:=C.unpack hn
      let J:=k-(maskSet n K.d).card
      let f : Fin C.m→Fin C.m := fun i=>⟨G.ref.permutation[i.val]!%C.m,Nat.mod_lt _ hm⟩
      let W0 : Matrix C.m := fun i j=>decode C.m q.rows (f i) (f j)
      let W := if G.ref.reverse then dual W0 else W0
      have hqS:=hp G.ref.index q hq
      have hqH : Hard (decode C.m q.rows)
          (if G.ref.reverse then C.m-1-J else J) (b-G.charge-1) := by
        cases q with
        | mk m j w rows =>
          change m=C.m at hqn
          dsimp [C,K,J,PackedCut.unpack] at hqk ⊢
          subst m;subst j
          exact budget_weaken hb hqS
      have hr' := fusedRenameCheck_valid hn hm hr
      have ⟨hW0,hE0⟩:=grouped_pullback hr' hqH
      have hW : Hard W J (b-G.charge-1) := by
        cases he:G.ref.reverse
        · simpa [W,W0,f,he] using hW0
        · have hj' : J<C.m := hj
          change Hard (if G.ref.reverse then dual W0 else W0) J (b-G.charge-1)
          rw [he,if_pos rfl]
          apply dual_sound hj'
          -- dual_sound reverses the relation and the rank; W0 is
          -- already in that reversed rank. Double dual is definitional.
          change Hard W0 (C.m-1-J) (b-G.charge-1)
          simpa [W0,f,he] using hW0
      have hE : ∀ a d, rel (K.induced (decode n P)) a d → rel W a d := by
        intro a d ha
        cases he:G.ref.reverse
        · have h := hE0 a d
          change (if G.ref.reverse then dual W0 else W0) a d=true
          rw [he,if_neg Bool.false_ne_true]
          change decode C.m q.rows (f a) (f d)=true
          apply h
          change (if G.ref.reverse then dual (K.induced (decode n P)) else K.induced (decode n P)) a d=true
          rw [he,if_neg Bool.false_ne_true]
          exact ha
        · have h := hE0 d a
          change (if G.ref.reverse then dual W0 else W0) a d=true
          rw [he,if_pos rfl]
          change decode C.m q.rows (f d) (f a)=true
          apply h
          change (if G.ref.reverse then dual (K.induced (decode n P)) else K.induced (decode n P)) d a=true
          rw [he,if_pos rfl]
          exact ha
      have hcut:=linearProjectionCheck_valid hv
      unfold groupCovers at hc
      simp only [dif_pos hn] at hc
      cases hi : K.keep i with
      | none =>
        apply grouped_extra_first hcut hne hE hW
        simpa [K,C,hi] using hc
      | some u =>
        cases hjj : K.keep j with
        | none =>
          apply grouped_extra_first hcut hne hE hW
          simpa [K,C,hi,hjj] using hc
        | some v =>
          apply grouped_retained_first hcut hi hjj hE hW
          have he : q.rows[G.ref.permutation[u.val]!%C.m]!.testBit (G.ref.permutation[v.val]!%C.m)=true ∨
              q.rows[G.ref.permutation[v.val]!%C.m]!.testBit (G.ref.permutation[u.val]!%C.m)=true := by
            simpa [K,C,hi,hjj,hq,Bool.or_eq_true] using hc
          cases hrev:G.ref.reverse
          · simpa [W,W0,f,hrev,decode] using he
          · simpa [W,W0,f,hrev,decode,dual,or_comm] using he
  · contradiction
#print axioms groupCovers_sound
end SelectionProjection.Certificate
