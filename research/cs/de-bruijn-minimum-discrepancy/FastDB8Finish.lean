import FastDB8Inverse0
import FastDB8Inverse1
import FastDB8Inverse2
import FastDB8Inverse3
import FastDB8Inverse4
import FastDB8Inverse5
import FastDB8Inverse6
import FastDB8Inverse7
import FastDB8Balance0
import FastDB8Balance1
import FastDB8Balance2
import FastDB8Balance3
import FastDB8Balance4
import FastDB8Balance5
import FastDB8Balance6
import FastDB8Balance7
namespace FastDB8
open ChunkedRange FastBalance FastWindowCheck
set_option maxHeartbeats 0
theorem inverse_0_16384 : checkRange inverse 0 16384=true := checkRange_split inverse 0 8192 8192 inverse_0_8192 inverse_8192_8192
theorem inverse_16384_16384 : checkRange inverse 16384 16384=true := checkRange_split inverse 16384 8192 8192 inverse_16384_8192 inverse_24576_8192
theorem inverse_0_32768 : checkRange inverse 0 32768=true := checkRange_split inverse 0 16384 16384 inverse_0_16384 inverse_16384_16384
theorem inverse_32768_16384 : checkRange inverse 32768 16384=true := checkRange_split inverse 32768 8192 8192 inverse_32768_8192 inverse_40960_8192
theorem inverse_49152_16384 : checkRange inverse 49152 16384=true := checkRange_split inverse 49152 8192 8192 inverse_49152_8192 inverse_57344_8192
theorem inverse_32768_32768 : checkRange inverse 32768 32768=true := checkRange_split inverse 32768 16384 16384 inverse_32768_16384 inverse_49152_16384
theorem inverse_0_65536 : checkRange inverse 0 65536=true := checkRange_split inverse 0 32768 32768 inverse_0_32768 inverse_32768_32768
theorem balance_0_256 : checkRange balance 0 256=true := checkRange_split balance 0 128 128 balance_0_128 balance_128_128
theorem balance_256_256 : checkRange balance 256 256=true := checkRange_split balance 256 128 128 balance_256_128 balance_384_128
theorem balance_0_512 : checkRange balance 0 512=true := checkRange_split balance 0 256 256 balance_0_256 balance_256_256
theorem balance_512_256 : checkRange balance 512 256=true := checkRange_split balance 512 128 128 balance_512_128 balance_640_128
theorem balance_768_256 : checkRange balance 768 256=true := checkRange_split balance 768 128 128 balance_768_128 balance_896_128
theorem balance_512_512 : checkRange balance 512 512=true := checkRange_split balance 512 256 256 balance_512_256 balance_768_256
theorem balance_0_1024 : checkRange balance 0 1024=true := checkRange_split balance 0 512 512 balance_0_512 balance_512_512
theorem db : N2Block.IsDeBruijn 8 4 (ChunkedFinite.letter w 65536) := db_of_inverse (by decide : 8≤64) (by decide : 64*1024=4^8) (fun i=>by simpa [inverse] using checkRange_sound inverse 0 65536 inverse_0_65536 i)
theorem bal : ∀ s L (a b:Fin 4), N2Block.occ (ChunkedFinite.letter w 65536) a s L≤N2Block.occ (ChunkedFinite.letter w 65536) b s L+8 := balance_of_blocks (by decide : 0<1024) (fun i=>by simpa [balance] using checkRange_sound balance 0 1024 balance_0_1024 i)
theorem certified : ∃ w:Nat→Fin 4,N2Block.IsDeBruijn 8 4 w ∧ ∀ s L (a b:Fin 4),L≤4^8 → N2Block.occ w a s L≤N2Block.occ w b s L+8 := ⟨ChunkedFinite.letter w 65536,db,fun s L a b _=>bal s L a b⟩
#print axioms FastDB8.certified
end FastDB8
