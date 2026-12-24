"""Source-size compression for the real checker. No correctness is
assumed for this encoder: Lean checks every decoded rule."""
import re,sys
sys.set_int_max_str_digits(0)
def pack(xs,w):
 z=0
 for i,x in enumerate(xs):
  assert 0<=x<1<<w,(x,w)
  z|=x<<(i*w)
 return z
def claim(c):
 n,k,b,rows=c
 return n|(k<<5)|(b<<10)|(pack(rows,16)<<16)
def cut(c):
 m,d,u,keep,embed,z=c
 return m|(d<<5)|(u<<21)|(pack(keep,5)<<37)|(pack(embed,4)<<117)|(pack(z,4)<<181)
def ref(r):
 i,f,rev,C,c=r
 return i|(pack(f,4)<<24)|(rev<<88)|((C is not None)<<89)|(c<<90)|((cut(C)if C is not None else 0)<<96)
def choice(a):
 tag,*args=a
 if tag=='.direct':side,R=args;return (side<<2)|(ref(R)<<11)
 if tag=='.retained':idx,side,R=args;return 1|(side<<2)|(idx<<3)|(ref(R)<<11)
 assert tag=='.extra';idx,R=args;return 2|(idx<<3)|(ref(R)<<11)
arity={'.classFirst':5,'.wordKey':3,'.phi':3,'.reference':1,'.rankTwo':0,'.zero':0,'.direct':2,'.retained':3,'.extra':2}
def parse(s):
 T=re.findall(r'#\[|[⟨⟩\[\],()]|\.\w+|\d+|true|false|none|some',s);i=0
 def read():
  nonlocal i
  a=T[i];i+=1
  if a.isdigit():return int(a)
  if a in ('true','false'):return int(a=='true')
  if a=='none':return None
  if a=='some':return read()
  if a in ('#[','[','⟨','('):
   close={'#[':']','[':']','⟨':'⟩','(':')'}[a];r=[]
   while T[i]!=close:
    r.append(read())
    if T[i]==',':i+=1
   i+=1
   return r
  assert a in arity,a
  return [a]+[read() for _ in range(arity[a])]
 r=read();assert i==len(T),(i,T[i:]);return r
def rule(r):
 tag,*a=r
 if tag=='.wordKey':
  p,m,e=a;return [0,pack(p,16),m|(e<<16)]
 if tag=='.phi':
  p,l,u=a;return [1,pack(p,16),pack(l,16),len(l)|(len(u)<<17),pack(u,16)]
 if tag=='.reference':return [2,ref(a[0])]
 if tag=='.rankTwo':return [4]
 if tag=='.zero':return [5]
 assert tag=='.classFirst';cuts,reps,cls,picks,choices=a
 return [3,len(cuts)|(len(reps)<<8)|(pack(cls,4)<<16),
   pack([x|(y<<4)for x,y in reps],8),pack(picks,8)]+[cut(C)|(c<<245)for C,c in cuts]+[choice(a)for a in choices]
src=open(sys.argv[1]).read();vals={}
def dc(m):
 nm,x=m.groups();v=claim(parse(x));vals[nm]=v
 return f'def {nm} : PackedClaim := unpackClaim {v}'
src=re.sub(r'def (\w+) : PackedClaim := (⟨[^\n]+⟩)',dc,src)
def dr(m):
 prior,nm,x,rest=m.groups();r=rule(parse(x));data='['+', '.join(map(str,r))+']'
 return f'  apply packedStep_sound (prior:={prior}) (claim:={vals[nm]}) (data:={data}){rest}'
src=re.sub(r'^  apply step_sound (#[^\n]*?\]) (\w+) \((\.[^\n]*)\)( \(by simp\))?$',lambda m:dr(type('M',(),{'groups':lambda self:(m[1],m[2],m[3],m[4]or'')})()),src,flags=re.M)
assert 'apply step_sound' not in src
src=src.replace('import PackedClassRules','import PackedDecode')
open(sys.argv[2],'w').write(src)
print('source bytes',len(open(sys.argv[1],'rb').read()),'->',len(src.encode()))
