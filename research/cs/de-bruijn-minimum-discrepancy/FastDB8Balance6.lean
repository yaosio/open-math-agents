import FastDB8Checks
namespace FastDB8
open ChunkedRange
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000
theorem balance_768_16 : checkRange balance 768 16=true := by decide
theorem balance_784_16 : checkRange balance 784 16=true := by decide
theorem balance_768_32 : checkRange balance 768 32=true := checkRange_split balance 768 16 16 balance_768_16 balance_784_16
theorem balance_800_16 : checkRange balance 800 16=true := by decide
theorem balance_816_16 : checkRange balance 816 16=true := by decide
theorem balance_800_32 : checkRange balance 800 32=true := checkRange_split balance 800 16 16 balance_800_16 balance_816_16
theorem balance_768_64 : checkRange balance 768 64=true := checkRange_split balance 768 32 32 balance_768_32 balance_800_32
theorem balance_832_16 : checkRange balance 832 16=true := by decide
theorem balance_848_16 : checkRange balance 848 16=true := by decide
theorem balance_832_32 : checkRange balance 832 32=true := checkRange_split balance 832 16 16 balance_832_16 balance_848_16
theorem balance_864_16 : checkRange balance 864 16=true := by decide
theorem balance_880_16 : checkRange balance 880 16=true := by decide
theorem balance_864_32 : checkRange balance 864 32=true := checkRange_split balance 864 16 16 balance_864_16 balance_880_16
theorem balance_832_64 : checkRange balance 832 64=true := checkRange_split balance 832 32 32 balance_832_32 balance_864_32
theorem balance_768_128 : checkRange balance 768 128=true := checkRange_split balance 768 64 64 balance_768_64 balance_832_64
#print axioms balance_768_128
end FastDB8
