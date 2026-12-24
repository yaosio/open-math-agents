import Mod16Wide000
import Mod16Wide001
import Mod16Wide002
import Mod16Wide003
import Mod16Wide004
import Mod16Wide005
import Mod16Wide006
import Mod16Wide007
import Mod16Wide008
import Mod16Wide009
import Mod16Wide010
import Mod16Wide011
import Mod16Wide012
import Mod16Wide013
import Mod16Wide014
import Mod16Wide015
import Mod16Wide016
import Mod16Wide017
import Mod16Wide018
import Mod16Wide019
import Mod16Wide020
import Mod16Wide021
import Mod16Wide022
import Mod16Wide023
import Mod16Wide024
import Mod16Wide025
import Mod16Wide026
import Mod16Wide027
import Mod16Charged000
import Mod16Charged001
import Mod16Charged002
import Mod16Charged003
import Mod16Charged004
import Mod16Charged005
import Mod16Project000
import Mod16Project001
import Mod16Other000
import Mod16Other001
import Mod16Other002
import Mod16Other003
import Mod16Other004
import Mod16Other005
import Mod16Other006
import Mod16Other007
import Mod16Other008
import WordRoot
namespace SelectionProjection.Certificate.WideGeneral.Mod16Root
open GlobalExactClaims
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000
def proofTree : GlobalProofTree T := (.join (.join (.join (.join (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide000.chunkProof) (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide001.chunkProof)) (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide002.chunkProof) (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide003.chunkProof) (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide004.chunkProof)))) (.join (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide005.chunkProof) (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide006.chunkProof) (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide007.chunkProof))) (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide008.chunkProof) (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide009.chunkProof) (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide010.chunkProof))))) (.join (.join (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide011.chunkProof) (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide012.chunkProof)) (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide013.chunkProof) (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide014.chunkProof) (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide015.chunkProof)))) (.join (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide016.chunkProof) (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide017.chunkProof) (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide018.chunkProof))) (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide019.chunkProof) (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide020.chunkProof) (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide021.chunkProof)))))) (.join (.join (.join (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide022.chunkProof) (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide023.chunkProof)) (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide024.chunkProof) (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide025.chunkProof) (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide026.chunkProof)))) (.join (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Wide027.chunkProof) (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Charged000.chunkProof) (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Charged001.chunkProof))) (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Charged002.chunkProof) (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Charged003.chunkProof) (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Charged004.chunkProof))))) (.join (.join (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Charged005.chunkProof) (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Project000.chunkProof) (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Project001.chunkProof))) (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Other000.chunkProof) (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Other001.chunkProof) (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Other002.chunkProof)))) (.join (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Other003.chunkProof) (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Other004.chunkProof) (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Other005.chunkProof))) (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Other006.chunkProof) (.join (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Other007.chunkProof) (.leaf SelectionProjection.Certificate.WideGeneral.Mod16Other008.chunkProof)))))))
theorem coverCheck : proofTree.cover&&&(2^T.count-1)=2^T.count-1 := by decide +kernel

theorem rootIdentity : T.claim 147975=⟨16,7,28,0⟩ := by
  have h:=linked 147975 (by decide)
  have hr:T.raw 147975=BT.fastRecord 147975%2^144:=by rw [h,T.record_raw]
  have hraw:BT.fastRecord 147975%2^144=0x70f0000000000000000000000000000000:=by decide +kernel
  unfold CompactClaimTable.claim
  rw [hr,hraw]
  rfl

theorem rootSound : (⟨16,7,28,0⟩:WordClaim).Sound := by
  rw [←rootIdentity]
  exact proofTree.tableSound coverCheck 147975 (by decide)

theorem no28 : ¬ ∃ t:LTSSelect16Statement.Tree,t.Selects8∧t.depth≤28 :=
  wordRoot_no28 rootSound

#print axioms no28
end SelectionProjection.Certificate.WideGeneral.Mod16Root
