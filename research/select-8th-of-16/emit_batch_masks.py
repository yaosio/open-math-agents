import sys,pathlib
w=int(sys.argv[1]);f=(1<<w)-1
diag=sum(f<<(w*(16*i+i))for i in range(16))
asc=sum(f<<(w*(16*i+j))for i in range(16) for j in range(i+1,16))
def lit(v,bits):
 if bits<=32768:return hex(v)
 h=bits//2
 return f'(join {lit(v&((1<<h)-1),h)} {lit(v>>h,bits-h)} {h})'
s=f'''import DirectFastMasks
namespace SelectionProjection.Certificate.WideGeneral
namespace Masks{w}
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000
def join (a b d:ℕ):ℕ:=a|||(b<<<d)
def diag : ℕ := {lit(diag,w*256)}
def asc : ℕ := {lit(asc,w*256)}
theorem hdiag:diag=planeDiagMask {w} := by decide +kernel
theorem hasc:asc=planeAscendingMask {w} := by decide +kernel
def masks:BatchMasks {w}:=⟨diag,asc,hdiag,hasc⟩
#print axioms masks
end Masks{w}
end SelectionProjection.Certificate.WideGeneral
'''
pathlib.Path(f'Masks{w}.lean').write_text(s)
