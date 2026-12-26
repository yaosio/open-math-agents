import FastDB8Checks
namespace FastDB8
open ChunkedRange
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000
theorem inverse_24576_1024 : checkRange inverse 24576 1024=true := by decide
theorem inverse_25600_1024 : checkRange inverse 25600 1024=true := by decide
theorem inverse_24576_2048 : checkRange inverse 24576 2048=true := checkRange_split inverse 24576 1024 1024 inverse_24576_1024 inverse_25600_1024
theorem inverse_26624_1024 : checkRange inverse 26624 1024=true := by decide
theorem inverse_27648_1024 : checkRange inverse 27648 1024=true := by decide
theorem inverse_26624_2048 : checkRange inverse 26624 2048=true := checkRange_split inverse 26624 1024 1024 inverse_26624_1024 inverse_27648_1024
theorem inverse_24576_4096 : checkRange inverse 24576 4096=true := checkRange_split inverse 24576 2048 2048 inverse_24576_2048 inverse_26624_2048
theorem inverse_28672_1024 : checkRange inverse 28672 1024=true := by decide
theorem inverse_29696_1024 : checkRange inverse 29696 1024=true := by decide
theorem inverse_28672_2048 : checkRange inverse 28672 2048=true := checkRange_split inverse 28672 1024 1024 inverse_28672_1024 inverse_29696_1024
theorem inverse_30720_1024 : checkRange inverse 30720 1024=true := by decide
theorem inverse_31744_1024 : checkRange inverse 31744 1024=true := by decide
theorem inverse_30720_2048 : checkRange inverse 30720 2048=true := checkRange_split inverse 30720 1024 1024 inverse_30720_1024 inverse_31744_1024
theorem inverse_28672_4096 : checkRange inverse 28672 4096=true := checkRange_split inverse 28672 2048 2048 inverse_28672_2048 inverse_30720_2048
theorem inverse_24576_8192 : checkRange inverse 24576 8192=true := checkRange_split inverse 24576 4096 4096 inverse_24576_4096 inverse_28672_4096
#print axioms inverse_24576_8192
end FastDB8
