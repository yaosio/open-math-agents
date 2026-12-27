from triangle_quotient_lift import *
def bitparallel(B,E):
 n=N-3;free=[i for i in range(n) if i not in B];d=len(free);Nbits=1<<d
 if d>22:return None
 allmask=(1<<Nbits)-1
 # Affine truth tables for tags, indexed by all free bit assignments.
 V=[0]*n
 for j,i in enumerate(free):
  width=1<<j
  pattern=((1<<width)-1)<<width
  span=2*width
  while span<Nbits:pattern|=pattern<<span;span*=2
  V[i]=pattern
 def xor_eval(row):
  v=0
  while row:
   l=row&-row;i=l.bit_length()-1;row^=l;v^=V[i]
  return v
 for j,(row,c) in sorted(B.items()):
  V[j]=xor_eval(row)^ (allmask if c&1 else 0)
 alive=allmask
 for es in sorted(E.values(),key=len):
  seen1=seen0=two1=two0=0
  for row,c in es:
   m=xor_eval(row)^(allmask if c&1 else 0)
   two1|=seen1&m;seen1|=m
   t=allmask^m;two0|=seen0&t;seen0|=t
  alive&=two1&two0
  if not alive:break
 return alive,Nbits
if __name__=='__main__':
 t=time.time();total=surv=0
 for H,tr,k in json.loads(Path('triangle-lift-eligible.json').read_text()):
  B,_,E,dat=prepare(tuple(H),tuple(tr))
  if B is None:continue
  alive,n=bitparallel(B,E);total+=n;surv+=alive.bit_count()
 print('all projected cases bit0 assignments',total,'survivors',surv,'seconds',time.time()-t)
