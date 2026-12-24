import SparseRouteInput
import SparseRouteKernel
namespace SelectionProjection.Certificate.WideGeneral
open SparseRouteInput
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000
theorem checked:sparseRecover packed 8192 Masks8192.diag route CachedMasks8192.tr=expected:=by decide +kernel
#print axioms checked
end SelectionProjection.Certificate.WideGeneral
