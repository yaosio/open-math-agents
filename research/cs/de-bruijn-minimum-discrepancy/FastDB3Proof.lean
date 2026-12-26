import FastDB3Data
import FastBalance
namespace FastDB3
open ChunkedRange FastBalance FastWindowCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000
def inverse (i:Nat):Bool:=invCheck 3 1 w inv i
def balance (i:Nat):Bool:=checkBlock 1 3 5 w pd ld i
theorem inverse_0_64 : checkRange inverse 0 64=true := by decide
theorem balance_0_1 : checkRange balance 0 1=true := by decide
theorem db : N2Block.IsDeBruijn 3 4 (ChunkedFinite.letter w 64) := db_of_inverse (by decide : 3≤64) (by decide : 64*1=4^3) (fun i=>by simpa [inverse] using checkRange_sound inverse 0 64 inverse_0_64 i)
theorem bal : ∀ s L (a b:Fin 4), N2Block.occ (ChunkedFinite.letter w 64) a s L≤N2Block.occ (ChunkedFinite.letter w 64) b s L+3 := balance_of_blocks (by decide : 0<1) (fun i=>by simpa [balance] using checkRange_sound balance 0 1 balance_0_1 i)
theorem certified : ∃ w:Nat→Fin 4,N2Block.IsDeBruijn 3 4 w ∧ ∀ s L (a b:Fin 4),L≤4^3 → N2Block.occ w a s L≤N2Block.occ w b s L+3 := ⟨ChunkedFinite.letter w 64,db,fun s L a b _=>bal s L a b⟩
#print axioms FastDB3.certified
end FastDB3
