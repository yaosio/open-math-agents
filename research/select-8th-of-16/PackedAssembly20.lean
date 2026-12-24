import PackedChunk0
import PackedChunk10
namespace SelectionProjection.Certificate.WideGeneral.Assembly
set_option maxRecDepth 1000000
set_option maxHeartbeats 100000000
theorem H0 : Chunk0.InputSound := inputListSound [] Chunk0.externalData rfl
theorem H10 : Chunk10.InputSound := inputListSound [Chunk0.c17 H0, Chunk0.c20 H0, Chunk0.c13 H0, Chunk0.c11 H0, Chunk0.c12 H0, Chunk0.c14 H0, Chunk0.c16 H0] Chunk10.externalData rfl
theorem finalClaim : (Chunk10.c19 H10).data.Sound := Chunk10.finalClaim H10
#print axioms finalClaim
end SelectionProjection.Certificate.WideGeneral.Assembly
