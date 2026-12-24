import PackedLedger

import WordMasks

namespace SelectionProjection.Certificate

set_option maxRecDepth 100000

set_option maxHeartbeats 100000000

def c0 : PackedClaim := ⟨7,3,7,#[6, 0, 0, 0, 0, 0, 0]⟩

theorem p0 : c0.Sound := by

  apply wordPhiCheck_sound (pred:=(fun x => (#[0, 1, 1, 0, 0, 0, 0][x.val]! : ℕ))) (succ:=(fun x => (#[6, 0, 0, 0, 0, 0, 0][x.val]! : ℕ))) (lower:=[7, 11, 13, 19, 21, 25, 35, 37, 41, 49, 56, 67, 69, 73, 81, 88, 97, 104, 112]) (upper:=[15, 23, 27, 29, 39, 43, 45, 51, 53, 57, 71, 75, 77, 83, 85, 89, 99, 101, 105, 113, 120])
  decide

def c1 : PackedClaim := ⟨7,3,7,#[2, 0, 2, 0, 0, 0, 0]⟩

theorem p1 : c1.Sound := by

  apply wordPhiCheck_sound (pred:=(fun x => (#[0, 5, 0, 0, 0, 0, 0][x.val]! : ℕ))) (succ:=(fun x => (#[2, 0, 2, 0, 0, 0, 0][x.val]! : ℕ))) (lower:=[7, 13, 21, 25, 28, 37, 41, 44, 49, 52, 56, 69, 73, 76, 81, 84, 88, 97, 100, 104, 112]) (upper:=[15, 23, 29, 39, 45, 53, 57, 60, 71, 77, 85, 89, 92, 101, 105, 108, 113, 116, 120])
  decide

def c2 : PackedClaim := ⟨7,3,6,#[14, 0, 8, 0, 0, 0, 0]⟩

theorem p2 : c2.Sound := by

  apply wordPhiCheck_sound (pred:=(fun x => (#[0, 1, 1, 5, 0, 0, 0][x.val]! : ℕ))) (succ:=(fun x => (#[14, 0, 8, 0, 0, 0, 0][x.val]! : ℕ))) (lower:=[7, 13, 19, 21, 35, 37, 49, 67, 69, 81, 97, 112]) (upper:=[15, 23, 29, 39, 45, 51, 53, 71, 77, 83, 85, 99, 101, 113])
  decide

def c3 : PackedClaim := ⟨7,3,6,#[10, 0, 8, 0, 0, 0, 0]⟩

theorem p3 : c3.Sound := by

  apply wordPhiCheck_sound (pred:=(fun x => (#[0, 1, 0, 5, 0, 0, 0][x.val]! : ℕ))) (succ:=(fun x => (#[10, 0, 8, 0, 0, 0, 0][x.val]! : ℕ))) (lower:=[7, 13, 19, 21, 35, 37, 49, 52, 67, 69, 81, 84, 97, 100, 112]) (upper:=[15, 23, 29, 39, 45, 51, 53, 71, 77, 83, 85, 99, 101, 113, 116])
  decide

def c4 : PackedClaim := ⟨7,3,6,#[18, 0, 8, 0, 0, 0, 0]⟩

theorem p4 : c4.Sound := by

  apply wordPhiCheck_sound (pred:=(fun x => (#[0, 1, 0, 4, 1, 0, 0][x.val]! : ℕ))) (succ:=(fun x => (#[18, 0, 8, 0, 0, 0, 0][x.val]! : ℕ))) (lower:=[7, 13, 19, 21, 35, 37, 44, 49, 67, 69, 76, 81, 97, 100]) (upper:=[15, 23, 29, 39, 45, 51, 53, 71, 77, 83, 85, 99, 101, 108, 113])
  decide

def c5 : PackedClaim := ⟨7,3,6,#[10, 8, 8, 0, 0, 0, 0]⟩

theorem p5 : c5.Sound := by

  apply wordPhiCheck_sound (pred:=(fun x => (#[0, 1, 0, 7, 0, 0, 0][x.val]! : ℕ))) (succ:=(fun x => (#[10, 8, 8, 0, 0, 0, 0][x.val]! : ℕ))) (lower:=[7, 19, 21, 35, 37, 49, 52, 67, 69, 81, 84, 97, 100, 112]) (upper:=[15, 23, 39, 51, 53, 71, 83, 85, 99, 101, 113, 116])
  decide

def c6 : PackedClaim := ⟨7,3,6,#[2, 0, 8, 0, 2, 0, 0]⟩

theorem p6 : c6.Sound := by

  apply wordPhiCheck_sound (pred:=(fun x => (#[0, 17, 0, 4, 0, 0, 0][x.val]! : ℕ))) (succ:=(fun x => (#[2, 0, 8, 0, 2, 0, 0][x.val]! : ℕ))) (lower:=[13, 19, 21, 28, 37, 44, 49, 52, 69, 76, 81, 84, 97, 100, 112]) (upper:=[23, 29, 45, 51, 53, 60, 77, 83, 85, 92, 101, 108, 113, 116])
  decide

def c7 : PackedClaim := ⟨7,3,5,#[14, 0, 8, 0, 32, 0, 0]⟩

theorem p7 : c7.Sound := by

  apply wordPhiCheck_sound (pred:=(fun x => (#[0, 1, 1, 5, 0, 16, 0][x.val]! : ℕ))) (succ:=(fun x => (#[14, 0, 8, 0, 32, 0, 0][x.val]! : ℕ))) (lower:=[7, 13, 19, 21, 49, 67, 69, 81, 112]) (upper:=[15, 23, 29, 51, 53, 71, 77, 83, 85, 113])
  decide

def c8 : PackedClaim := ⟨7,3,5,#[10, 0, 8, 0, 32, 0, 0]⟩

theorem p8 : c8.Sound := by

  apply fastKeyCheck_sound (mask:=21) (e:=(⟨6,by decide⟩ : Fin 7))
  decide

def c9 : PackedClaim := ⟨7,3,5,#[66, 0, 8, 0, 32, 0, 0]⟩

theorem p9 : c9.Sound := by

  apply wordPhiCheck_sound (pred:=(fun x => (#[0, 1, 0, 4, 0, 16, 1][x.val]! : ℕ))) (succ:=(fun x => (#[66, 0, 8, 0, 32, 0, 0][x.val]! : ℕ))) (lower:=[7, 13, 19, 21, 28, 49, 52, 67, 69, 81]) (upper:=[15, 23, 29, 51, 53, 60, 71, 77, 83, 85, 113])
  decide

def c10 : PackedClaim := ⟨7,3,5,#[10, 8, 8, 0, 32, 0, 0]⟩

theorem p10 : c10.Sound := by

  apply wordPhiCheck_sound (pred:=(fun x => (#[0, 1, 0, 7, 0, 16, 0][x.val]! : ℕ))) (succ:=(fun x => (#[10, 8, 8, 0, 32, 0, 0][x.val]! : ℕ))) (lower:=[7, 19, 21, 49, 52, 67, 69, 81, 84, 112]) (upper:=[15, 23, 51, 53, 71, 83, 85, 113, 116])
  decide

def c11 : PackedClaim := ⟨7,3,5,#[2, 0, 8, 0, 32, 0, 2]⟩

theorem p11 : c11.Sound := by

  apply wordPhiCheck_sound (pred:=(fun x => (#[0, 65, 0, 4, 0, 16, 0][x.val]! : ℕ))) (succ:=(fun x => (#[2, 0, 8, 0, 32, 0, 2][x.val]! : ℕ))) (lower:=[13, 21, 28, 49, 52, 67, 69, 76, 81, 84, 112]) (upper:=[29, 53, 60, 71, 77, 83, 85, 92, 113, 116])
  decide

def c12 : PackedClaim := ⟨7,3,6,#[2, 0, 8, 0, 32, 0, 0]⟩

def choice12 (a b : Fin 7) : Bool × Reference 7 :=
  match a.val, b.val with

  | 0, 2 => (true, 7, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 2, 0 => (false, 7, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 0, 3 => (true, 8, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 3, 0 => (false, 8, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 0, 4 => (true, 7, (fun x => ⟨#[0, 1, 4, 5, 2, 3, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 4, 0 => (false, 7, (fun x => ⟨#[0, 1, 4, 5, 2, 3, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 0, 5 => (true, 8, (fun x => ⟨#[0, 1, 4, 5, 2, 3, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 5, 0 => (false, 8, (fun x => ⟨#[0, 1, 4, 5, 2, 3, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 0, 6 => (true, 9, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 0 => (false, 9, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 1, 2 => (false, 8, (fun x => ⟨#[2, 3, 0, 1, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 2, 1 => (true, 8, (fun x => ⟨#[2, 3, 0, 1, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 1, 3 => (true, 10, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 3, 1 => (false, 10, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 1, 4 => (false, 8, (fun x => ⟨#[2, 3, 4, 5, 0, 1, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 4, 1 => (true, 8, (fun x => ⟨#[2, 3, 4, 5, 0, 1, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 1, 5 => (true, 10, (fun x => ⟨#[0, 1, 4, 5, 2, 3, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 5, 1 => (false, 10, (fun x => ⟨#[0, 1, 4, 5, 2, 3, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 1, 6 => (false, 11, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 1 => (true, 11, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 2, 4 => (true, 7, (fun x => ⟨#[4, 5, 0, 1, 2, 3, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 4, 2 => (false, 7, (fun x => ⟨#[4, 5, 0, 1, 2, 3, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 2, 5 => (true, 8, (fun x => ⟨#[4, 5, 0, 1, 2, 3, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 5, 2 => (false, 8, (fun x => ⟨#[4, 5, 0, 1, 2, 3, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 2, 6 => (true, 9, (fun x => ⟨#[2, 3, 0, 1, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 2 => (false, 9, (fun x => ⟨#[2, 3, 0, 1, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 3, 4 => (false, 8, (fun x => ⟨#[4, 5, 2, 3, 0, 1, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 4, 3 => (true, 8, (fun x => ⟨#[4, 5, 2, 3, 0, 1, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 3, 5 => (true, 10, (fun x => ⟨#[4, 5, 0, 1, 2, 3, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 5, 3 => (false, 10, (fun x => ⟨#[4, 5, 0, 1, 2, 3, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 3, 6 => (false, 11, (fun x => ⟨#[2, 3, 0, 1, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 3 => (true, 11, (fun x => ⟨#[2, 3, 0, 1, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 4, 6 => (true, 9, (fun x => ⟨#[2, 3, 4, 5, 0, 1, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 4 => (false, 9, (fun x => ⟨#[2, 3, 4, 5, 0, 1, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 5, 6 => (false, 11, (fun x => ⟨#[2, 3, 4, 5, 0, 1, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 5 => (true, 11, (fun x => ⟨#[2, 3, 4, 5, 0, 1, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | _, _ => (true, 0, fun x => x)

theorem p12 : c12.Sound := by

  apply branchRefCheck_sound (prior := #[c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]) (choice := choice12)

  · intro q hq

    have hh : q = c0 ∨ q = c1 ∨ q = c2 ∨ q = c3 ∨ q = c4 ∨ q = c5 ∨ q = c6 ∨ q = c7 ∨ q = c8 ∨ q = c9 ∨ q = c10 ∨ q = c11 := by simpa using hq

    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

    · exact p0

    · exact p1

    · exact p2

    · exact p3

    · exact p4

    · exact p5

    · exact p6

    · exact p7

    · exact p8

    · exact p9

    · exact p10

    · exact p11

  · decide

def c13 : PackedClaim := ⟨7,3,7,#[2, 0, 8, 0, 0, 0, 0]⟩

def choice13 (a b : Fin 7) : Bool × Reference 7 :=
  match a.val, b.val with

  | 0, 2 => (true, 2, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 2, 0 => (false, 2, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 0, 3 => (true, 3, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 3, 0 => (false, 3, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 0, 4 => (true, 4, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 4, 0 => (false, 4, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 0, 5 => (true, 4, (fun x => ⟨#[0, 1, 2, 3, 5, 4, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 5, 0 => (false, 4, (fun x => ⟨#[0, 1, 2, 3, 5, 4, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 0, 6 => (true, 4, (fun x => ⟨#[0, 1, 2, 3, 5, 6, 4][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 0 => (false, 4, (fun x => ⟨#[0, 1, 2, 3, 5, 6, 4][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 1, 2 => (false, 3, (fun x => ⟨#[2, 3, 0, 1, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 2, 1 => (true, 3, (fun x => ⟨#[2, 3, 0, 1, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 1, 3 => (true, 5, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 3, 1 => (false, 5, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 1, 4 => (false, 6, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 4, 1 => (true, 6, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 1, 5 => (false, 6, (fun x => ⟨#[0, 1, 2, 3, 5, 4, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 5, 1 => (true, 6, (fun x => ⟨#[0, 1, 2, 3, 5, 4, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 1, 6 => (false, 6, (fun x => ⟨#[0, 1, 2, 3, 5, 6, 4][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 1 => (true, 6, (fun x => ⟨#[0, 1, 2, 3, 5, 6, 4][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 2, 4 => (true, 4, (fun x => ⟨#[2, 3, 0, 1, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 4, 2 => (false, 4, (fun x => ⟨#[2, 3, 0, 1, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 2, 5 => (true, 4, (fun x => ⟨#[2, 3, 0, 1, 5, 4, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 5, 2 => (false, 4, (fun x => ⟨#[2, 3, 0, 1, 5, 4, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 2, 6 => (true, 4, (fun x => ⟨#[2, 3, 0, 1, 5, 6, 4][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 2 => (false, 4, (fun x => ⟨#[2, 3, 0, 1, 5, 6, 4][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 3, 4 => (false, 6, (fun x => ⟨#[2, 3, 0, 1, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 4, 3 => (true, 6, (fun x => ⟨#[2, 3, 0, 1, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 3, 5 => (false, 6, (fun x => ⟨#[2, 3, 0, 1, 5, 4, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 5, 3 => (true, 6, (fun x => ⟨#[2, 3, 0, 1, 5, 4, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 3, 6 => (false, 6, (fun x => ⟨#[2, 3, 0, 1, 5, 6, 4][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 3 => (true, 6, (fun x => ⟨#[2, 3, 0, 1, 5, 6, 4][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 4, 5 => (true, 12, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 5, 4 => (false, 12, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 4, 6 => (true, 12, (fun x => ⟨#[0, 1, 2, 3, 4, 6, 5][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 4 => (false, 12, (fun x => ⟨#[0, 1, 2, 3, 4, 6, 5][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 5, 6 => (true, 12, (fun x => ⟨#[0, 1, 2, 3, 6, 4, 5][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 5 => (false, 12, (fun x => ⟨#[0, 1, 2, 3, 6, 4, 5][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | _, _ => (true, 0, fun x => x)

theorem p13 : c13.Sound := by

  apply branchRefCheck_sound (prior := #[c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]) (choice := choice13)

  · intro q hq

    have hh : q = c0 ∨ q = c1 ∨ q = c2 ∨ q = c3 ∨ q = c4 ∨ q = c5 ∨ q = c6 ∨ q = c7 ∨ q = c8 ∨ q = c9 ∨ q = c10 ∨ q = c11 ∨ q = c12 := by simpa using hq

    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

    · exact p0

    · exact p1

    · exact p2

    · exact p3

    · exact p4

    · exact p5

    · exact p6

    · exact p7

    · exact p8

    · exact p9

    · exact p10

    · exact p11

    · exact p12

  · decide

def c14 : PackedClaim := ⟨7,3,8,#[2, 0, 0, 0, 0, 0, 0]⟩

def choice14 (a b : Fin 7) : Bool × Reference 7 :=
  match a.val, b.val with

  | 0, 2 => (true, 0, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 2, 0 => (false, 0, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 0, 3 => (true, 0, (fun x => ⟨#[0, 1, 3, 2, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 3, 0 => (false, 0, (fun x => ⟨#[0, 1, 3, 2, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 0, 4 => (true, 0, (fun x => ⟨#[0, 1, 3, 4, 2, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 4, 0 => (false, 0, (fun x => ⟨#[0, 1, 3, 4, 2, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 0, 5 => (true, 0, (fun x => ⟨#[0, 1, 3, 4, 5, 2, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 5, 0 => (false, 0, (fun x => ⟨#[0, 1, 3, 4, 5, 2, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 0, 6 => (true, 0, (fun x => ⟨#[0, 1, 3, 4, 5, 6, 2][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 0 => (false, 0, (fun x => ⟨#[0, 1, 3, 4, 5, 6, 2][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 1, 2 => (false, 1, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 2, 1 => (true, 1, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 1, 3 => (false, 1, (fun x => ⟨#[0, 1, 3, 2, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 3, 1 => (true, 1, (fun x => ⟨#[0, 1, 3, 2, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 1, 4 => (false, 1, (fun x => ⟨#[0, 1, 3, 4, 2, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 4, 1 => (true, 1, (fun x => ⟨#[0, 1, 3, 4, 2, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 1, 5 => (false, 1, (fun x => ⟨#[0, 1, 3, 4, 5, 2, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 5, 1 => (true, 1, (fun x => ⟨#[0, 1, 3, 4, 5, 2, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 1, 6 => (false, 1, (fun x => ⟨#[0, 1, 3, 4, 5, 6, 2][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 1 => (true, 1, (fun x => ⟨#[0, 1, 3, 4, 5, 6, 2][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 2, 3 => (true, 13, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 3, 2 => (false, 13, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 2, 4 => (true, 13, (fun x => ⟨#[0, 1, 2, 4, 3, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 4, 2 => (false, 13, (fun x => ⟨#[0, 1, 2, 4, 3, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 2, 5 => (true, 13, (fun x => ⟨#[0, 1, 2, 4, 5, 3, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 5, 2 => (false, 13, (fun x => ⟨#[0, 1, 2, 4, 5, 3, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 2, 6 => (true, 13, (fun x => ⟨#[0, 1, 2, 4, 5, 6, 3][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 2 => (false, 13, (fun x => ⟨#[0, 1, 2, 4, 5, 6, 3][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 3, 4 => (true, 13, (fun x => ⟨#[0, 1, 4, 2, 3, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 4, 3 => (false, 13, (fun x => ⟨#[0, 1, 4, 2, 3, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 3, 5 => (true, 13, (fun x => ⟨#[0, 1, 4, 2, 5, 3, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 5, 3 => (false, 13, (fun x => ⟨#[0, 1, 4, 2, 5, 3, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 3, 6 => (true, 13, (fun x => ⟨#[0, 1, 4, 2, 5, 6, 3][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 3 => (false, 13, (fun x => ⟨#[0, 1, 4, 2, 5, 6, 3][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 4, 5 => (true, 13, (fun x => ⟨#[0, 1, 4, 5, 2, 3, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 5, 4 => (false, 13, (fun x => ⟨#[0, 1, 4, 5, 2, 3, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 4, 6 => (true, 13, (fun x => ⟨#[0, 1, 4, 5, 2, 6, 3][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 4 => (false, 13, (fun x => ⟨#[0, 1, 4, 5, 2, 6, 3][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 5, 6 => (true, 13, (fun x => ⟨#[0, 1, 4, 5, 6, 2, 3][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 5 => (false, 13, (fun x => ⟨#[0, 1, 4, 5, 6, 2, 3][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | _, _ => (true, 0, fun x => x)

theorem p14 : c14.Sound := by

  apply branchRefCheck_sound (prior := #[c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) (choice := choice14)

  · intro q hq

    have hh : q = c0 ∨ q = c1 ∨ q = c2 ∨ q = c3 ∨ q = c4 ∨ q = c5 ∨ q = c6 ∨ q = c7 ∨ q = c8 ∨ q = c9 ∨ q = c10 ∨ q = c11 ∨ q = c12 ∨ q = c13 := by simpa using hq

    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

    · exact p0

    · exact p1

    · exact p2

    · exact p3

    · exact p4

    · exact p5

    · exact p6

    · exact p7

    · exact p8

    · exact p9

    · exact p10

    · exact p11

    · exact p12

    · exact p13

  · decide

def c15 : PackedClaim := ⟨7,3,9,#[0, 0, 0, 0, 0, 0, 0]⟩

def choice15 (a b : Fin 7) : Bool × Reference 7 :=
  match a.val, b.val with

  | 0, 1 => (true, 14, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 1, 0 => (false, 14, (fun x => ⟨#[0, 1, 2, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 0, 2 => (true, 14, (fun x => ⟨#[0, 2, 1, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 2, 0 => (false, 14, (fun x => ⟨#[0, 2, 1, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 0, 3 => (true, 14, (fun x => ⟨#[0, 2, 3, 1, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 3, 0 => (false, 14, (fun x => ⟨#[0, 2, 3, 1, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 0, 4 => (true, 14, (fun x => ⟨#[0, 2, 3, 4, 1, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 4, 0 => (false, 14, (fun x => ⟨#[0, 2, 3, 4, 1, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 0, 5 => (true, 14, (fun x => ⟨#[0, 2, 3, 4, 5, 1, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 5, 0 => (false, 14, (fun x => ⟨#[0, 2, 3, 4, 5, 1, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 0, 6 => (true, 14, (fun x => ⟨#[0, 2, 3, 4, 5, 6, 1][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 0 => (false, 14, (fun x => ⟨#[0, 2, 3, 4, 5, 6, 1][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 1, 2 => (true, 14, (fun x => ⟨#[2, 0, 1, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 2, 1 => (false, 14, (fun x => ⟨#[2, 0, 1, 3, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 1, 3 => (true, 14, (fun x => ⟨#[2, 0, 3, 1, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 3, 1 => (false, 14, (fun x => ⟨#[2, 0, 3, 1, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 1, 4 => (true, 14, (fun x => ⟨#[2, 0, 3, 4, 1, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 4, 1 => (false, 14, (fun x => ⟨#[2, 0, 3, 4, 1, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 1, 5 => (true, 14, (fun x => ⟨#[2, 0, 3, 4, 5, 1, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 5, 1 => (false, 14, (fun x => ⟨#[2, 0, 3, 4, 5, 1, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 1, 6 => (true, 14, (fun x => ⟨#[2, 0, 3, 4, 5, 6, 1][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 1 => (false, 14, (fun x => ⟨#[2, 0, 3, 4, 5, 6, 1][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 2, 3 => (true, 14, (fun x => ⟨#[2, 3, 0, 1, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 3, 2 => (false, 14, (fun x => ⟨#[2, 3, 0, 1, 4, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 2, 4 => (true, 14, (fun x => ⟨#[2, 3, 0, 4, 1, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 4, 2 => (false, 14, (fun x => ⟨#[2, 3, 0, 4, 1, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 2, 5 => (true, 14, (fun x => ⟨#[2, 3, 0, 4, 5, 1, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 5, 2 => (false, 14, (fun x => ⟨#[2, 3, 0, 4, 5, 1, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 2, 6 => (true, 14, (fun x => ⟨#[2, 3, 0, 4, 5, 6, 1][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 2 => (false, 14, (fun x => ⟨#[2, 3, 0, 4, 5, 6, 1][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 3, 4 => (true, 14, (fun x => ⟨#[2, 3, 4, 0, 1, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 4, 3 => (false, 14, (fun x => ⟨#[2, 3, 4, 0, 1, 5, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 3, 5 => (true, 14, (fun x => ⟨#[2, 3, 4, 0, 5, 1, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 5, 3 => (false, 14, (fun x => ⟨#[2, 3, 4, 0, 5, 1, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 3, 6 => (true, 14, (fun x => ⟨#[2, 3, 4, 0, 5, 6, 1][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 3 => (false, 14, (fun x => ⟨#[2, 3, 4, 0, 5, 6, 1][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 4, 5 => (true, 14, (fun x => ⟨#[2, 3, 4, 5, 0, 1, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 5, 4 => (false, 14, (fun x => ⟨#[2, 3, 4, 5, 0, 1, 6][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 4, 6 => (true, 14, (fun x => ⟨#[2, 3, 4, 5, 0, 6, 1][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 4 => (false, 14, (fun x => ⟨#[2, 3, 4, 5, 0, 6, 1][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 5, 6 => (true, 14, (fun x => ⟨#[2, 3, 4, 5, 6, 0, 1][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | 6, 5 => (false, 14, (fun x => ⟨#[2, 3, 4, 5, 6, 0, 1][x.val]! % 7, Nat.mod_lt _ (by decide)⟩))

  | _, _ => (true, 0, fun x => x)

theorem p15 : c15.Sound := by

  apply branchRefCheck_sound (prior := #[c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14]) (choice := choice15)

  · intro q hq

    have hh : q = c0 ∨ q = c1 ∨ q = c2 ∨ q = c3 ∨ q = c4 ∨ q = c5 ∨ q = c6 ∨ q = c7 ∨ q = c8 ∨ q = c9 ∨ q = c10 ∨ q = c11 ∨ q = c12 ∨ q = c13 ∨ q = c14 := by simpa using hq

    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

    · exact p0

    · exact p1

    · exact p2

    · exact p3

    · exact p4

    · exact p5

    · exact p6

    · exact p7

    · exact p8

    · exact p9

    · exact p10

    · exact p11

    · exact p12

    · exact p13

    · exact p14

  · decide

#print axioms p15
end SelectionProjection.Certificate
