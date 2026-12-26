import FastDB8Checks
namespace FastDB8
open ChunkedRange
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000
theorem balance_512_16 : checkRange balance 512 16=true := by decide
theorem balance_528_16 : checkRange balance 528 16=true := by decide
theorem balance_512_32 : checkRange balance 512 32=true := checkRange_split balance 512 16 16 balance_512_16 balance_528_16
theorem balance_544_16 : checkRange balance 544 16=true := by decide
theorem balance_560_16 : checkRange balance 560 16=true := by decide
theorem balance_544_32 : checkRange balance 544 32=true := checkRange_split balance 544 16 16 balance_544_16 balance_560_16
theorem balance_512_64 : checkRange balance 512 64=true := checkRange_split balance 512 32 32 balance_512_32 balance_544_32
theorem balance_576_16 : checkRange balance 576 16=true := by decide
theorem balance_592_16 : checkRange balance 592 16=true := by decide
theorem balance_576_32 : checkRange balance 576 32=true := checkRange_split balance 576 16 16 balance_576_16 balance_592_16
theorem balance_608_16 : checkRange balance 608 16=true := by decide
theorem balance_624_16 : checkRange balance 624 16=true := by decide
theorem balance_608_32 : checkRange balance 608 32=true := checkRange_split balance 608 16 16 balance_608_16 balance_624_16
theorem balance_576_64 : checkRange balance 576 64=true := checkRange_split balance 576 32 32 balance_576_32 balance_608_32
theorem balance_512_128 : checkRange balance 512 128=true := checkRange_split balance 512 64 64 balance_512_64 balance_576_64
#print axioms balance_512_128
end FastDB8
