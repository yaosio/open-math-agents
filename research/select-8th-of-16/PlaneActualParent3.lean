import CompactSegmentParent
namespace SelectionProjection.Certificate.WideGeneral.StrictLinkedBench
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000
def joinWords (a b d:ℕ):ℕ:=a|||(b<<<d)
def width : ℕ := 8
def coords : Route := [(0,8), (0,5), (0,2), (0,10), (0,7), (0,4), (0,1), (0,9), (0,6), (0,3)]
theorem coordOK : coordTransposeCheck 3 8 coords=true := by decide +kernel
def T : CompactClaimTable := ⟨#[0x14460000000000000000000c00800000000010460000000000000000000000c0050000001045000000000000000000040000000008001046000000000000000000000080060004000c4500000000000000000000000001000a000c25000000000000000000000040010000000c45000000000000000000000040030000000c45000000000000000000000060030000], 8⟩
theorem hCount : T.count≤2^32 := by decide +kernel
def PR : RunTable := (.join (.run 4 2) (.run 7 2))
def Proute : Route := []
theorem Pvalid : PR.idsValid T.count=true := by decide +kernel
theorem Psize : PR.size=2^3 := by decide +kernel
theorem ProuteOK : Proute.all (planeStageValid width)=true := by decide +kernel
def QR : RunTable := (.join (.join (.run 0 0) (.join (.run 1 0) (.run 2 0))) (.join (.join (.run 3 0) (.run 5 1)) (.join (.run 5 0) (.run 6 0))))
def Qroute : Route := [(4,0x0), (2,0x0), (1,0x0), (2,0x0), (4,0x0)]
theorem Qvalid : QR.idsValid T.count=true := by decide +kernel
theorem Qsize : QR.size=2^3 := by decide +kernel
theorem QrouteOK : Qroute.all (planeStageValid width)=true := by decide +kernel
def D : ℕ := 0x400
def U : ℕ := 0x7a0001000000
def S : ℕ := 0x85fffefffbff
def C : ℕ := 0x12000000020000000000000000000000000000000000000000000000000000010100410120000000000000000000000001000000800000000000000000000000000004000000000000000000000000101200080400
def J : ℕ := 0xfb04
def R : ℕ := 0x60
def rs : Route := [(8, 0x0), (4, 0x29080400), (2, 0x280000000000), (1, 0x2800c000c6), (2, 0x290800008042), (4, 0x29080044), (8, 0x0)]
def PC : ℕ := strictNat (PR.packWith T.record 256) fun v=>strictNat (coordRouteWord v (3+8) coords) fun w=>planeRoute w width 8 Proute
def QC : ℕ := strictNat (QR.packWith T.record 256) fun v=>strictNat (coordRouteWord v (3+8) coords) fun w=>planeRoute w width 8 Qroute
theorem checked : compactStrictCheck PC QC D U S C R J width rs=true := by decide +kernel
#print axioms checked
theorem Precord {l:ℕ} (hl:l<width) : planeWord PC width l 256=T.record (PR.lookup (bitRouteMap Proute l)) := by
  simp only [PC,strictNat_eq]
  exact compactGather_record (T:=T) (R:=PR) (A:=PR.packWith T.record 256) (B:=coordRouteWord (PR.packWith T.record 256) (3+8) coords) (k:=3) (l:=l) (coords:=coords) (route:=Proute) Pvalid hCount Psize rfl coordOK rfl ProuteOK rfl hl
theorem Qrecord {l:ℕ} (hl:l<width) : planeWord QC width l 256=T.record (QR.lookup (bitRouteMap Qroute l)) := by
  simp only [QC,strictNat_eq]
  exact compactGather_record (T:=T) (R:=QR) (A:=QR.packWith T.record 256) (B:=coordRouteWord (QR.packWith T.record 256) (3+8) coords) (k:=3) (l:=l) (coords:=coords) (route:=Qroute) Qvalid hCount Qsize rfl coordOK rfl QrouteOK rfl hl
theorem completeGroup {l:ℕ} (hl:l<width) :
    QR.lookup (bitRouteMap Qroute l)<PR.lookup (bitRouteMap Proute l) ∧ ((T.claim (QR.lookup (bitRouteMap Qroute l))).Sound→
      ∀ i j:Fin (T.claim (PR.lookup (bitRouteMap Proute l))).n,i≠j→
      (planeWord C width l 256).testBit (16*i.val+j.val)=true→
      ∀ a t:Tree (T.claim (PR.lookup (bitRouteMap Proute l))).n,¬selectsWithin (.cmp i j a t)
        (rel (wordMatrix (T.claim (PR.lookup (bitRouteMap Proute l))).n (T.claim (PR.lookup (bitRouteMap Proute l))).word))
        (T.claim (PR.lookup (bitRouteMap Proute l))).k (T.claim (PR.lookup (bitRouteMap Proute l))).b) := by
  have hp0:=planeRoute_index_bound hl ProuteOK
  have hq0:=planeRoute_index_bound hl QrouteOK
  have hp:=RunTable.lookup_idsBound Pvalid (j:=bitRouteMap Proute l) (by rw [Psize];exact hp0)
  have hq:=RunTable.lookup_idsBound Qvalid (j:=bitRouteMap Qroute l) (by rw [Qsize];exact hq0)
  exact compactStrictCheck_sound hl (Precord hl) (Qrecord hl) (hp.trans_le hCount) (hq.trans_le hCount) checked
#print axioms completeGroup

def parent (a:ℕ):ℕ := PR.lookup (bitRouteMap Proute a)
def IDs : ℕ := PC>>>(width*144)
def required : ℕ := 0x1010000010000000000000000000001000101000100000000000000000000010100010100000000000000000000000001010001010000000000000000000000000101000100000000000000000000010100010100
theorem coveredStrict : strictNat PC (fun pc=>strictNat C (fun c=>planeSegCovered
  (pc>>>(width*144)) c required width 3))=true := by decide +kernel
theorem covered : planeSegCovered IDs C required width 3=true := by
  simpa only [strictNat_eq,IDs] using coveredStrict
theorem parentID {a:ℕ} (ha:a<width):
    planeWord IDs width a 32=parent a := by
  have hp0:=planeRoute_index_bound ha ProuteOK
  have hp:=RunTable.lookup_idsBound Pvalid (j:=bitRouteMap Proute a) (by rw [Psize];exact hp0)
  exact compactField_id (Precord ha) (hp.trans_le hCount)
theorem groupAt (a:ℕ) (ha:a<width):
    ∀ i j:Fin (T.claim (parent a)).n,i≠j→
      (planeWord C width a 256).testBit (16*i.val+j.val)=true→
      ∃ ref,ref<parent a ∧ ((T.claim ref).Sound→∀ x y:Tree (T.claim (parent a)).n,
        ¬selectsWithin (.cmp i j x y) (rel (wordMatrix (T.claim (parent a)).n
          (T.claim (parent a)).word)) (T.claim (parent a)).k (T.claim (parent a)).b) := by
  intro i j hne hc
  have hh:=completeGroup ha
  exact ⟨QR.lookup (bitRouteMap Qroute a),hh.1,fun hs=>hh.2 hs i j hne hc⟩
theorem actualRequired : ∀ i j:Fin (T.claim 4).n,i≠j→
      ¬rel (wordMatrix (T.claim 4).n (T.claim 4).word) i j→
      ¬rel (wordMatrix (T.claim 4).n (T.claim 4).word) j i→
      (planeWord required width 0 256).testBit (16*i.val+j.val)=true := by decide +kernel
theorem actualBase (i:ℕ) (hi:i<4):(T.claim i).Sound := by
  have hh:i=0 ∨ i=1 ∨ i=2 ∨ i=3:=by omega
  rcases hh with rfl|rfl|rfl|rfl
  all_goals exact staticCheck_sound (by decide +kernel)
theorem actualParent : (T.claim 4).Sound := by
  apply compactSegmentParentStep (parent:=parent) (IDs:=IDs) (C:=C)
    (required:=required) (width:=width) (l:=0) (s:=3)
    (by decide) (by decide) (by decide) (by decide) (fun _ h=>parentID h) covered groupAt
  · intro i j hne hij hji
    exact ⟨i,j,hne,Twins.refl _ i,Twins.refl _ j,actualRequired i j hne hij hji⟩
  · exact ⟨⟨0,by decide⟩,⟨1,by decide⟩,by decide,by decide +kernel⟩
  · exact actualBase
#print axioms actualParent
end SelectionProjection.Certificate.WideGeneral.StrictLinkedBench
