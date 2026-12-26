import FastDB8Checks
namespace FastDB8
open ChunkedRange
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000
theorem balance_640_16 : checkRange balance 640 16=true := by decide
theorem balance_656_16 : checkRange balance 656 16=true := by decide
theorem balance_640_32 : checkRange balance 640 32=true := checkRange_split balance 640 16 16 balance_640_16 balance_656_16
theorem balance_672_16 : checkRange balance 672 16=true := by decide
theorem balance_688_16 : checkRange balance 688 16=true := by decide
theorem balance_672_32 : checkRange balance 672 32=true := checkRange_split balance 672 16 16 balance_672_16 balance_688_16
theorem balance_640_64 : checkRange balance 640 64=true := checkRange_split balance 640 32 32 balance_640_32 balance_672_32
theorem balance_704_16 : checkRange balance 704 16=true := by decide
theorem balance_720_16 : checkRange balance 720 16=true := by decide
theorem balance_704_32 : checkRange balance 704 32=true := checkRange_split balance 704 16 16 balance_704_16 balance_720_16
theorem balance_736_16 : checkRange balance 736 16=true := by decide
theorem balance_752_16 : checkRange balance 752 16=true := by decide
theorem balance_736_32 : checkRange balance 736 32=true := checkRange_split balance 736 16 16 balance_736_16 balance_752_16
theorem balance_704_64 : checkRange balance 704 64=true := checkRange_split balance 704 32 32 balance_704_32 balance_736_32
theorem balance_640_128 : checkRange balance 640 128=true := checkRange_split balance 640 64 64 balance_640_64 balance_704_64
#print axioms balance_640_128
end FastDB8
