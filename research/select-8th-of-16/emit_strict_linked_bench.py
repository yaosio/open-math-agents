"""Derive all normalized batch values in a strict Nat checker.
Input is the reproducible compact benchmark; no repeated matrix literals."""
import sys,re
k=int(sys.argv[1]);offset=next((int(a.split('=' )[1])for a in sys.argv if a.startswith('--offset=')),0);suffix=f'Offset{offset}'if offset else '';p=f'PlaneCompactLinkedBench{k}{suffix}.lean'
s=open(p).read().splitlines();o=[]
for x in s:
    if x.startswith('import '):o.append('import PackedRunTree' if '--packed-runs' in sys.argv else 'import StrictPlaneCheck')
    elif x.startswith('namespace '):o.append('namespace SelectionProjection.Certificate.WideGeneral.StrictLinkedBench')
    elif '--packed-runs' in sys.argv and x.startswith(('def PR :','def QR :')):
        tag=x[4:6]
        leaves=[(int(i),int(j))for i,j in re.findall(r'\(\.run (\d+) (\d+)\)',x)]
        assert leaves
        assert all(i<2**24 and j<256 for i,j in leaves)
        v=sum((i|(j<<24))<<(32*k)for k,(i,j) in enumerate(leaves))
        o.append(f'def {tag} : RunTable := packedRunTree 0x{v:x} {(len(leaves)-1).bit_length()} 0 {len(leaves)}')
    elif x.startswith(('set_option','def joinWords','def width','def coords','theorem coordOK','def T :','theorem hCount','def PR :','def QR :','def Proute :','def Qroute :','theorem Pvalid','theorem Qvalid','theorem Psize','theorem Qsize','theorem ProuteOK','theorem QrouteOK','def D :','def U :','def S :','def C :','def J :','def R :','def rs :')):
        o.append(x)
o += [
 f'def PC : ℕ := strictNat (PR.packWith T.record 256) fun v=>strictNat (coordRouteWord v ({k}+8) coords) fun w=>planeRoute w width 8 Proute',
 f'def QC : ℕ := strictNat (QR.packWith T.record 256) fun v=>strictNat (coordRouteWord v ({k}+8) coords) fun w=>planeRoute w width 8 Qroute',
 'theorem checked : compactStrictCheck PC QC D U S C R J width rs=true := by decide +kernel',
 '#print axioms checked',
 f'theorem Precord {{l:ℕ}} (hl:l<width) : planeWord PC width l 256=T.record (PR.lookup (bitRouteMap Proute l)) := by',
 '  simp only [PC,strictNat_eq]',
 f'  exact compactGather_record (T:=T) (R:=PR) (A:=PR.packWith T.record 256) (B:=coordRouteWord (PR.packWith T.record 256) ({k}+8) coords) (k:={k}) (l:=l) (coords:=coords) (route:=Proute) Pvalid hCount Psize rfl coordOK rfl ProuteOK rfl hl',
 f'theorem Qrecord {{l:ℕ}} (hl:l<width) : planeWord QC width l 256=T.record (QR.lookup (bitRouteMap Qroute l)) := by',
 '  simp only [QC,strictNat_eq]',
 f'  exact compactGather_record (T:=T) (R:=QR) (A:=QR.packWith T.record 256) (B:=coordRouteWord (QR.packWith T.record 256) ({k}+8) coords) (k:={k}) (l:=l) (coords:=coords) (route:=Qroute) Qvalid hCount Qsize rfl coordOK rfl QrouteOK rfl hl',
 'theorem completeGroup {l:ℕ} (hl:l<width) :',
 '    QR.lookup (bitRouteMap Qroute l)<PR.lookup (bitRouteMap Proute l) ∧ ((T.claim (QR.lookup (bitRouteMap Qroute l))).Sound→',
 '      ∀ i j:Fin (T.claim (PR.lookup (bitRouteMap Proute l))).n,i≠j→',
 '      (planeWord C width l 256).testBit (16*i.val+j.val)=true→',
 '      ∀ a t:Tree (T.claim (PR.lookup (bitRouteMap Proute l))).n,¬selectsWithin (.cmp i j a t)',
 '        (rel (wordMatrix (T.claim (PR.lookup (bitRouteMap Proute l))).n (T.claim (PR.lookup (bitRouteMap Proute l))).word))',
 '        (T.claim (PR.lookup (bitRouteMap Proute l))).k (T.claim (PR.lookup (bitRouteMap Proute l))).b) := by',
 '  have hp0:=planeRoute_index_bound hl ProuteOK',
 '  have hq0:=planeRoute_index_bound hl QrouteOK',
 '  have hp:=RunTable.lookup_idsBound Pvalid (j:=bitRouteMap Proute l) (by rw [Psize];exact hp0)',
 '  have hq:=RunTable.lookup_idsBound Qvalid (j:=bitRouteMap Qroute l) (by rw [Qsize];exact hq0)',
 '  exact compactStrictCheck_sound hl (Precord hl) (Qrecord hl) (hp.trans_le hCount) (hq.trans_le hCount) checked',
 '#print axioms completeGroup',
 'end SelectionProjection.Certificate.WideGeneral.StrictLinkedBench']
out=f'PlaneStrictLinkedBench{k}{suffix}.lean'
open(out,'w').write('\n'.join(o)+'\n')
print('strict benchmark bytes',sum(len(x)+1 for x in o))
