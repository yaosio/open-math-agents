import FastDB8Checks
namespace FastDB8
open ChunkedRange
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000
theorem inverse_57344_1024 : checkRange inverse 57344 1024=true := by decide
theorem inverse_58368_1024 : checkRange inverse 58368 1024=true := by decide
theorem inverse_57344_2048 : checkRange inverse 57344 2048=true := checkRange_split inverse 57344 1024 1024 inverse_57344_1024 inverse_58368_1024
theorem inverse_59392_1024 : checkRange inverse 59392 1024=true := by decide
theorem inverse_60416_1024 : checkRange inverse 60416 1024=true := by decide
theorem inverse_59392_2048 : checkRange inverse 59392 2048=true := checkRange_split inverse 59392 1024 1024 inverse_59392_1024 inverse_60416_1024
theorem inverse_57344_4096 : checkRange inverse 57344 4096=true := checkRange_split inverse 57344 2048 2048 inverse_57344_2048 inverse_59392_2048
theorem inverse_61440_1024 : checkRange inverse 61440 1024=true := by decide
theorem inverse_62464_1024 : checkRange inverse 62464 1024=true := by decide
theorem inverse_61440_2048 : checkRange inverse 61440 2048=true := checkRange_split inverse 61440 1024 1024 inverse_61440_1024 inverse_62464_1024
theorem inverse_63488_1024 : checkRange inverse 63488 1024=true := by decide
theorem inverse_64512_1024 : checkRange inverse 64512 1024=true := by decide
theorem inverse_63488_2048 : checkRange inverse 63488 2048=true := checkRange_split inverse 63488 1024 1024 inverse_63488_1024 inverse_64512_1024
theorem inverse_61440_4096 : checkRange inverse 61440 4096=true := checkRange_split inverse 61440 2048 2048 inverse_61440_2048 inverse_63488_2048
theorem inverse_57344_8192 : checkRange inverse 57344 8192=true := checkRange_split inverse 57344 4096 4096 inverse_57344_4096 inverse_61440_4096
#print axioms inverse_57344_8192
end FastDB8
