import SparseRouteInput
namespace SelectionProjection.Certificate.WideGeneral
open SparseRouteInput
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000
theorem checked:planeVertexRoute Q 8192 route=expected:=by decide +kernel
#print axioms checked
end SelectionProjection.Certificate.WideGeneral
