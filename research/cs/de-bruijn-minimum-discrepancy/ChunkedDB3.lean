import ChunkedFinite
namespace ChunkedDB3
open ChunkedFinite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def w : Data := .leaf 0x3b95b3217a37099f81d8bd1293f1ab5
def inv : Data := .leaf 0x21d487eaae1c997011cb01a44f90730833297e1dcba15b9b7ab625d04816b35dbf28e43e27b9f150d8af645b4ff236bd
def pd : Data := .node 2 (.node 1 (.leaf 0x298a3294a3290a329083314a3294a3214a3194a3218c3218a3214a3210a320ca318ca318c8318c63) (.leaf 0x210831908318c83210a3294c3294a3214a32148321083294a3290a3210a3190a319083214a321483)) (.node 1 (.leaf 0x294c3294a329483214832108320c83290a3210a32108319083214a3298c3294c3294a3290a329083) (.leaf 0x21083294a3318c3298c3294c3214c3210c3210a3210832106320c6318c632108319083214a3210a3))
def ld : Data := .leaf 0x839d07c1d07be106b5b0
def good (i:Nat):Prop:=ok 3 64 w inv pd ld 5 i
instance (i:Nat):Decidable (good i):=by unfold good;infer_instance
theorem block_0_64 : ∀ i:Fin 64,good (0+i.val) := by decide
theorem certified : ∃ f:Nat→Fin 4,N2Block.IsDeBruijn 3 4 f ∧ ∀ s L a b,L≤4^3 → N2Block.occ f a s L≤N2Block.occ f b s L+3 := result (by simpa only [Nat.zero_add, good] using block_0_64)
#print axioms ChunkedDB3.certified
end ChunkedDB3
