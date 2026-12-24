import LookupLedger
namespace SelectionProjection.Certificate.MaskGeneral

/-- A low-bit binary trie, optionally containing small list blocks.
The semantic checker is lookup-parametric, so no unchecked assumption
about this representation or its ordering is used in a proof. -/
inductive LookupTree (α : Type) where
  | empty
  | leaf (a : α)
  | branch (even odd : LookupTree α)

def treeLookup {α : Type} : LookupTree α → ℕ → Option α
  | .empty, _ => none
  | .leaf a, i => if i = 0 then some a else none
  | .branch ev od, i =>
    if i.testBit 0 then treeLookup od (i / 2) else treeLookup ev (i / 2)

def treeBlockLookup {α : Type} (width : ℕ) (t : LookupTree (List α))
    (i : ℕ) : Option α := do
  let l ← treeLookup t (i / width)
  l[i % width]?

end SelectionProjection.Certificate.MaskGeneral
