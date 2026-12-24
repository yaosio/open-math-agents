import PackedGeneralRules

import StatementBridge

namespace SelectionProjection.Certificate.General

set_option maxRecDepth 1000000

set_option maxHeartbeats 100000000

def a0 : PackedClaim := ⟨16,7,25,#[6, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

def a1 : PackedClaim := ⟨15,6,25,#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

def a2 : PackedClaim := ⟨15,7,25,#[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

def a3 : PackedClaim := ⟨16,7,26,#[2, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

def a4 : PackedClaim := ⟨15,7,26,#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

def assumptions : Array PackedClaim := #[a0, a1, a2, a3, a4]

def c0 : PackedClaim := ⟨16,7,26,#[6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem p0 (H : ∀ q ∈ assumptions, q.Sound) : c0.Sound := by

  apply step_sound #[a1, a2, a0] c0 (.cachedFirst #[⟨⟨15,1,0,#[15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],#[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],#[0, 14, 15, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,0⟩, ⟨⟨15,0,2,#[0, 15, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],#[0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],#[0, 15, 14, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,0⟩] #[(0,3), (3,0), (1,2), (1,3), (3,1), (3,4)] #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 2, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 4, 4, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1, 4, 4, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1, 4, 4, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1, 4, 4, 5, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1, 4, 4, 5, 5, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 1, 4, 4, 5, 5, 5, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 1, 4, 4, 5, 5, 5, 5, 5, 5, 0, 5, 5, 5, 5, 5, 5, 1, 4, 4, 5, 5, 5, 5, 5, 5, 5, 0, 5, 5, 5, 5, 5, 1, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 0, 5, 5, 5, 5, 1, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 5, 5, 5, 1, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 5, 5, 1, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 5, 1, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0] #[.extra 0 ⟨0,#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],false,none,0⟩, .extra 0 ⟨0,#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],false,none,0⟩, .extra 1 ⟨1,#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],false,none,0⟩, .extra 1 ⟨1,#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],false,none,0⟩, .extra 1 ⟨1,#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],false,none,0⟩, .direct true ⟨2,#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],false,none,0⟩])

  · intro q hq

    have hh : q = a1 ∨ q = a2 ∨ q = a0 := by simpa using hq

    rcases hh with rfl|rfl|rfl

    · exact H a1 (Array.mem_iff_getElem?.mpr ⟨1,by rfl⟩)

    · exact H a2 (Array.mem_iff_getElem?.mpr ⟨2,by rfl⟩)

    · exact H a0 (Array.mem_iff_getElem?.mpr ⟨0,by rfl⟩)

  · decide +kernel

def c1 : PackedClaim := ⟨16,7,27,#[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem p1 (H : ∀ q ∈ assumptions, q.Sound) : c1.Sound := by

  apply step_sound #[c0, a4, a3] c1 (.cachedFirst #[⟨⟨15,0,2,#[0, 15, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],#[0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],#[0, 15, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,0⟩] #[(0,2), (2,0), (1,2), (2,1), (2,3)] #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 3, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 3, 4, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 3, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 3, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 3, 4, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 3, 4, 4, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 4, 1, 3, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 1, 3, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 1, 3, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 4, 4, 1, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 4, 1, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 1, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 1, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 1, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0] #[.direct true ⟨0,#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],false,none,0⟩, .direct false ⟨0,#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],false,none,0⟩, .extra 0 ⟨1,#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],false,none,0⟩, .extra 0 ⟨1,#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],false,none,0⟩, .direct true ⟨2,#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],false,none,0⟩])

  · intro q hq

    have hh : q = c0 ∨ q = a4 ∨ q = a3 := by simpa using hq

    rcases hh with rfl|rfl|rfl

    · exact p0 H

    · exact H a4 (Array.mem_iff_getElem?.mpr ⟨4,by rfl⟩)

    · exact H a3 (Array.mem_iff_getElem?.mpr ⟨3,by rfl⟩)

  · decide +kernel

theorem no28_conditional (H : ∀ q ∈ assumptions, q.Sound) :
  ¬ ∃ t : LTSSelect16Statement.Tree, t.Selects8 ∧ t.depth ≤ 28 := by
  apply LTSSelect16Statement.no_28_if_pair_no27
  have hs := p1 H
  exact noSelection_weaken (fun i j h => by
    rcases h with h | ⟨rfl,rfl⟩
    · exact False.elim h
    · rfl) hs
#print axioms no28_conditional
end SelectionProjection.Certificate.General
