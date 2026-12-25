import Lean
/- Original finite checker from nlhoahiep, PR359333, with strengthened prefix square check. Ordinary timing harness only. -/
namespace OrigPrefix
def mis (X n a ℓ : Nat) : Bool :=
  !(Nat.beq (X / 4 ^ a % 4 ^ (n - (a + ℓ)) % 4 ^ ℓ) (X / 4 ^ (a + ℓ) % 4 ^ (n - (a + ℓ)) % 4 ^ ℓ))

/-- No square of half-length `≤ k` that starts at `a` and contains position `b`. -/
def noSq (X n b a : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => (Nat.ble (a + 2 * (k + 1)) b || mis X n a (k + 1)) && noSq X n b a k

/-- The same for all starts `≤ a`. -/
def noSqs (X n b L : Nat) : Nat → Bool
  | 0 => noSq X n b 0 L
  | a + 1 => noSq X n b (a + 1) L && noSqs X n b L a

/-- Whatever follows the prefix coded by `W` (length `m`), inserting `c` at gap `b` completes no
square of half-length `≤ L`. -/
def sure (L W m b c : Nat) : Bool :=
  Nat.ble b m && noSqs (W % 4 ^ b + 4 ^ b * (c + 4 * (W / 4 ^ b))) (m + 1) b L b

/-- The word coded by `W` (length `m`) ends with a square of half-length at most `k`. -/
def endsq (W m : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => (Nat.ble (2 * (k + 1)) m &&
      Nat.beq (W / 4 ^ (m - 2 * (k + 1)) % 4 ^ (k + 1)) (W / 4 ^ (m - (k + 1)) % 4 ^ (k + 1))) ||
      endsq W m k

/-- Look for `k` pairs of `P` that are `sure`; continue with the others and the missing number. -/
def scan (L W m : Nat) (K : List (Nat × Nat) → Nat → Bool) :
    List (Nat × Nat) → List (Nat × Nat) → Nat → Bool
  | [], rest, k => K rest k
  | p :: P, rest, k => bif sure L W m p.1 p.2 then
      (bif Nat.beq k 1 then true else scan L W m K P rest (k - 1))
    else scan L W m K P (p :: rest) k

/-- Every square-free continuation of the word coded by `W` gets `k` pairs of `P` that are
`sure`. -/
def chk (L : Nat) : Nat → Nat → Nat → List (Nat × Nat) → Nat → Bool
  | 0, _, _, _, _ => false
  | f + 1, m, W, P, k => scan L W m (fun P' k' =>
      (endsq (W + 0 * 4 ^ m) (m + 1) L || chk L f (m + 1) (W + 0 * 4 ^ m) P' k') &&
      ((endsq (W + 1 * 4 ^ m) (m + 1) L || chk L f (m + 1) (W + 1 * 4 ^ m) P' k') &&
      ((endsq (W + 2 * 4 ^ m) (m + 1) L || chk L f (m + 1) (W + 2 * 4 ^ m) P' k') &&
      (endsq (W + 3 * 4 ^ m) (m + 1) L || chk L f (m + 1) (W + 3 * 4 ^ m) P' k')))) P [] k


def P : List (Nat × Nat) := [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3),(5,0),(5,1),(5,2),(5,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk012 : chk 7 16 3 36 P 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk0102 : chk 7 15 4 132 P 5 = true := by decide +kernel
end OrigPrefix
#print axioms OrigPrefix.chk012
#print axioms OrigPrefix.chk0102

