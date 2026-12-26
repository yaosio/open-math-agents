import FastDB8Data
import FastBalance
namespace FastDB8
open ChunkedRange FastBalance FastWindowCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000
def inverse (i:Nat):Bool:=invCheck 8 1024 w inv i
def balance (i:Nat):Bool:=checkBlock 1024 8 5 w pd ld i
end FastDB8
