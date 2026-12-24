import pathlib,sys
k=int(sys.argv[1]);t=k+8;N=1<<t
f=[(i+8)%t for i in range(t)];seen=set();stages=[]
for a in range(t):
 if a in seen:continue
 cyc=[];x=a
 while x not in seen:seen.add(x);cyc.append(x);x=f[x]
 for y in cyc[1:]:stages.append(tuple(sorted((a,y))))
def repeat(v,w,k):
 for i in range(k):v|=v<<(w<<i)
 return v
def idxzero(p):return repeat((1<<(1<<p))-1,1<<(p+1),t-p-1)
def idxone(p):return repeat(((1<<(1<<p))-1)<<(1<<p),1<<(p+1),t-p-1)
def lit(v,bits):
 if bits<=32768:return hex(v)
 h=bits//2
 return f'(Masks8192.join {lit(v&((1<<h)-1),h)} {lit(v>>h,bits-h)} {h})'
coords='['+', '.join(f'({a},{b})'for a,b in stages)+']'
lines=[f'import CachedMasks8192\nimport CachedCoordinateMasks\nnamespace SelectionProjection.Certificate.WideGeneral\nnamespace Coord{k}\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 200000000',f'def coords : Route := {coords}']
for i,(a,b) in enumerate(stages):
 M=idxone(a)&idxzero(b)
 lines.append(f'def mask{i}:ℕ := {lit(M,N)}')
 lines.append(f'theorem h{i}:mask{i}=idxMask {t} {a} {b}:=by decide +kernel')
tr='['+', '.join(f'({(1<<b)-(1<<a)},mask{i})'for i,(a,b) in enumerate(stages))+']'
lines.append(f'def tr:BitRoute := {tr}')
lines.append('theorem htr:tr=coords.map (fun r=>(2^r.2-2^r.1,idxMask ('+str(k)+'+8) r.1 r.2)) := by\n  simp only [tr,coords,List.map_cons,List.map_nil,'+', '.join('h'+str(i)for i in range(len(stages)))+']\n  rfl')
lines.append(f'def masks:CachedCoord {k} coords:=⟨tr,htr⟩\n#print axioms masks\nend Coord{k}\nend SelectionProjection.Certificate.WideGeneral')
pathlib.Path(f'Coord{k}.lean').write_text('\n'.join(lines)+'\n')
