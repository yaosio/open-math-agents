import IntervalGeometry
namespace LB
open Finset
variable {α:Type*} [Fintype α] [DecidableEq α]
set_option maxHeartbeats 200000000
set_option linter.unusedSectionVars false

noncomputable def intervalSet (s:α→Fin 3) (b:Fin 3):Finset α :=
  univ.filter fun z=>s z=b

lemma mem_intervalSet {s:α→Fin 3} {b:Fin 3} {z:α}:
    z∈intervalSet s b ↔ s z=b := by simp [intervalSet]

theorem intervalSet_move_to {s:α→Fin 3} {x y:α} {b:Fin 3}
    (hb:b≠1) (hx:s x=1) (hy:s y=1):
    intervalSet (moveInterval s x y b) b=insert x (insert y (intervalSet s b)) := by
  ext z
  simp only [mem_intervalSet,Finset.mem_insert,moveInterval]
  split <;> tauto

theorem intervalSet_move_middle {s:α→Fin 3} {x y:α} {b:Fin 3}
    (hb:b≠1):
    intervalSet (moveInterval s x y b) 1=((intervalSet s 1).erase x).erase y := by
  ext z
  simp only [mem_intervalSet,Finset.mem_erase,moveInterval]
  split
  · rename_i h
    tauto
  · rename_i h
    push_neg at h
    tauto

theorem intervalSet_move_other {s:α→Fin 3} {x y:α} {b c:Fin 3}
    (hb:b≠c) (hc:c≠1) (hx:s x=1) (hy:s y=1):
    intervalSet (moveInterval s x y b) c=intervalSet s c := by
  ext z
  simp only [mem_intervalSet,moveInterval]
  split
  · rename_i h
    rcases h with rfl|rfl <;> simp_all [Ne.symm hc]
  · rfl

theorem intervalSet_move_to_card {s:α→Fin 3} {x y:α} {b:Fin 3}
    (hb:b≠1) (hx:s x=1) (hy:s y=1) (hne:x≠y):
    (intervalSet (moveInterval s x y b) b).card=(intervalSet s b).card+2 := by
  rw [intervalSet_move_to hb hx hy,Finset.card_insert_of_notMem,Finset.card_insert_of_notMem]
  · simp [mem_intervalSet,hy,Ne.symm hb]
  · simp [mem_intervalSet,hx,hne,Ne.symm hb]

theorem intervalSet_move_middle_card {s:α→Fin 3} {x y:α} {b:Fin 3}
    (hb:b≠1) (hx:s x=1) (hy:s y=1) (hne:x≠y):
    (intervalSet (moveInterval s x y b) 1).card+2=(intervalSet s 1).card := by
  rw [intervalSet_move_middle hb]
  have hx':x∈intervalSet s 1:=mem_intervalSet.mpr hx
  have hy':y∈(intervalSet s 1).erase x:=Finset.mem_erase.mpr ⟨Ne.symm hne,mem_intervalSet.mpr hy⟩
  have h1:=Finset.card_erase_add_one hx'
  have h2:=Finset.card_erase_add_one hy'
  omega

abbrev IntervalToken (α:Type*) := (α→Fin 3) × List Bool

def IntervalValid (P:SPO α) (k:ℕ) (t:IntervalToken α):Prop :=
  IntervalBlocks P t.1 ∧
  (intervalSet t.1 0).card+2*t.2.count true=k-1 ∧
  (intervalSet t.1 2).card+2*t.2.count false=Fintype.card α-k ∧
  (intervalSet t.1 1).card=2*t.2.length+1 ∧
  t.2.length≤Fintype.card α

theorem intervalToken_nonempty_word {P:SPO α} {k:ℕ} {s:α→Fin 3} {w:List Bool}
    (h:IntervalValid P k (s,w)) {x y:α} (hne:x≠y) (hx:s x=1) (hy:s y=1):
    w≠[] := by
  intro he
  subst w
  have hM:=h.2.2.2.1
  have hh:({x,y}:Finset α)⊆intervalSet s 1:=by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact mem_intervalSet.mpr hx
    · exact mem_intervalSet.mpr hy
  have hcard:=Finset.card_le_card hh
  simp [hne] at hcard
  simp at hM
  omega

/-- The first word bit provides the Pascal injection: remove it and
move the compared pair to its indicated extreme. Both outcomes admit
the new token. No binomial identity need be trusted. -/
theorem intervalToken_move {P:SPO α} {k:ℕ} {s:α→Fin 3} {w:List Bool} {v:Bool}
    (h:IntervalValid P k (s,v::w)) {x y:α}
    (hne:x≠y) (hx:s x=1) (hy:s y=1) (hxy:¬P.le y x) (hyx:¬P.le x y):
    let b:Fin 3:=if v then 0 else 2
    IntervalValid (P.add x y) k (moveInterval s x y b,w) ∧
    IntervalValid (P.add y x) k (moveInterval s x y b,w) := by
  have hm:=h.2.2.2.1
  have hn:=h.2.2.2.2
  have hL:=h.2.1
  have hU:=h.2.2.1
  cases v
  · simp only [Bool.false_eq_true,if_false]
    have hg:=intervalBlocks_move_both h.1 hx hy (b:=2) (Or.inr rfl) hxy hyx
    have hA:=intervalSet_move_to_card (b:=2) (by decide) hx hy hne
    have hB:=intervalSet_move_middle_card (b:=2) (by decide) hx hy hne
    have hC:=congrArg Finset.card (intervalSet_move_other (b:=2) (c:=0) (by decide) (by decide) hx hy)
    simp at hL hU hm hn
    constructor <;> refine ⟨?_,?_,?_,?_,?_⟩ <;> dsimp only [Prod.fst,Prod.snd]
    · exact hg.1
    · omega
    · omega
    · omega
    · omega
    · exact hg.2
    · omega
    · omega
    · omega
    · omega
  · simp only [if_true]
    have hg:=intervalBlocks_move_both h.1 hx hy (b:=0) (Or.inl rfl) hxy hyx
    have hA:=intervalSet_move_to_card (b:=0) (by decide) hx hy hne
    have hB:=intervalSet_move_middle_card (b:=0) (by decide) hx hy hne
    have hC:=congrArg Finset.card (intervalSet_move_other (b:=0) (c:=2) (by decide) (by decide) hx hy)
    simp at hL hU hm hn
    constructor <;> refine ⟨?_,?_,?_,?_,?_⟩ <;> dsimp only [Prod.fst,Prod.snd]
    · exact hg.1
    · omega
    · omega
    · omega
    · omega
    · exact hg.2
    · omega
    · omega
    · omega
    · omega

#print axioms intervalToken_move
end LB
