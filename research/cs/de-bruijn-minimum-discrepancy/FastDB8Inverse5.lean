import FastDB8Checks
namespace FastDB8
open ChunkedRange
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000
theorem inverse_40960_1024 : checkRange inverse 40960 1024=true := by decide
theorem inverse_41984_1024 : checkRange inverse 41984 1024=true := by decide
theorem inverse_40960_2048 : checkRange inverse 40960 2048=true := checkRange_split inverse 40960 1024 1024 inverse_40960_1024 inverse_41984_1024
theorem inverse_43008_1024 : checkRange inverse 43008 1024=true := by decide
theorem inverse_44032_1024 : checkRange inverse 44032 1024=true := by decide
theorem inverse_43008_2048 : checkRange inverse 43008 2048=true := checkRange_split inverse 43008 1024 1024 inverse_43008_1024 inverse_44032_1024
theorem inverse_40960_4096 : checkRange inverse 40960 4096=true := checkRange_split inverse 40960 2048 2048 inverse_40960_2048 inverse_43008_2048
theorem inverse_45056_1024 : checkRange inverse 45056 1024=true := by decide
theorem inverse_46080_1024 : checkRange inverse 46080 1024=true := by decide
theorem inverse_45056_2048 : checkRange inverse 45056 2048=true := checkRange_split inverse 45056 1024 1024 inverse_45056_1024 inverse_46080_1024
theorem inverse_47104_1024 : checkRange inverse 47104 1024=true := by decide
theorem inverse_48128_1024 : checkRange inverse 48128 1024=true := by decide
theorem inverse_47104_2048 : checkRange inverse 47104 2048=true := checkRange_split inverse 47104 1024 1024 inverse_47104_1024 inverse_48128_1024
theorem inverse_45056_4096 : checkRange inverse 45056 4096=true := checkRange_split inverse 45056 2048 2048 inverse_45056_2048 inverse_47104_2048
theorem inverse_40960_8192 : checkRange inverse 40960 8192=true := checkRange_split inverse 40960 4096 4096 inverse_40960_4096 inverse_45056_4096
#print axioms inverse_40960_8192
end FastDB8
