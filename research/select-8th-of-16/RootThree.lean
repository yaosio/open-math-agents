import RootFour
import PairedTransfer
namespace SelectionProjection.Certificate.General

def base14 : PackedClaim := ⟨14,6,24,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩

theorem a1_of_base14 (h : base14.Sound) : a1.Sound := by
  apply fastGeneralRefCheck_sound (prior:=#[base14])
    (R:=⟨0,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13],false,
      some ⟨14,0,16384,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],
        #[0,1,2,3,4,5,6,7,8,9,10,11,12,13],#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]⟩,1⟩)
  · intro q hq
    have hh : q=base14 := by simpa using hq
    rw [hh]
    exact h
  · decide +kernel

theorem a4_of_base14 (h : base14.Sound) : a4.Sound := by
  have hl : ¬ ∃ t : Tree 14,selectsWithin t (fun _ _=>False) 6 24 :=
    noSelection_weaken (Q:=rel (decode base14.n base14.rows)) (fun _ _ h=>h.elim) h
  have hu : ¬ ∃ t : Tree 14,selectsWithin t (fun _ _=>False) 7 24 := by
    intro ht
    exact hl ((rank_dual_iff (fun (_ _ : Fin 14)=>False) 7 24 (by decide)).mp ht)
  have hh := adjacent_rank_plus_two (n:=14) (by decide) 7 25 (by decide) (by decide) hl hu
  apply noSelection_weaken (Q:=fun _ _ => False) _ hh
  have hh' : ∀ i j : Fin 15, decode 15 a4.rows i j = false := by decide +kernel
  intro i j hij
  have he : decode 15 a4.rows i j = true := hij
  rw [hh' i j] at he
  contradiction

theorem no28_from_three (h0 : a0.Sound) (h3 : a3.Sound) (h14 : base14.Sound) :
    ¬ ∃ t : LTSSelect16Statement.Tree, t.Selects8 ∧ t.depth ≤ 28 :=
  no28_from_four h0 (a1_of_base14 h14) h3 (a4_of_base14 h14)

#print axioms no28_from_three
end SelectionProjection.Certificate.General
