from final_collision_repair import *
from verify_halo_paths import edit,endpoint
from compact_pump_contacts import parts,free
P,C,J=seed(5)
B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
for pair in B.values():
 for i,e in pair:
  for T,z in e[-1]:
   T=cv(T)
   if tuple(z)!=(1,)*5:I[signature(T)[0]].append(T)
@lru_cache(maxsize=150000)
def block(S):return might_core(S)or may_collide(S,PROMO)or any(may_collide(S,T)for T in I[signature(S)[0]])
def add(V):assert P.add(V);C.add(V,True)
for typ,kind,p,hit in json.load(open('final-candidates-verified-5.json')):
 J.add(cv(p[0]))
 if typ=='route':
  for z in p[2:-1]:add(cv(z))
 elif typ=='bridge':add(cv(p[2]))
 elif typ=='phase':
  for z in (p[2],p[4]):add(cv(z))
def allowed(V):return not block(V)and permitted(V)[0]and P.conflict(V)is None and SH.hub_compatible(V)
def terminal(V):
 if not allowed(V):return None
 h=private_same(V)
 if h is not None:return h
 if C.find(V,True) is not None:return V
 h=SH.terminal(V)
 if h is not None and exact_audit(h)[0] and same(h,V) and gap(h)==gap(V):return h
 return None
def change(S,i,k,b):
 a,l,PP=S[i];Z=(0,)*len(PP)
 for L,R in parts(a,l,PP,k,edit=True):
  V=coalesce(S[:i]+L+((b,1,Z),)+R+S[i+1:])
  if free(tuple(a for a,l,p in V)) and edit(S,V):yield V
def find(S):
 for k in reversed(range(S[3][1])):
  for b in (3,2,0,1):
   for V in change(S,3,k,b):
    if not allowed(V):continue
    for h in range(min(5,S[0][1])):
     # same first run; compare direct source marker edit
     for W in change(V,0,h,0):
      E=terminal(W)
      if E is None:continue
      local=Palette()
      if not local.add(V)or not local.add(W):continue
      return [S,S,V,V,W,E]
 # try alternate first edit in any run, second marker anywhere.
 for T in [S]+sorted(set(compact_orient(S))-{S},key=halo_score,reverse=True):
  for V in sorted(set(compact_edit(T)),key=halo_score,reverse=True):
   if not edit(T,V) or not allowed(V):continue
   for R in [V]+sorted(set(compact_orient(V))-{V},key=halo_score,reverse=True):
    for W in sorted(set(compact_edit(R)),key=halo_score,reverse=True):
     if not edit(R,W):continue
     E=terminal(W)
     if E is None:continue
     local=Palette()
     if not local.add(V)or not local.add(W):continue
     return [S,T,V,R,W,E]
 return None
saved=dict(json.load(open("agent-base5-last-four.json")))
A=[]
for i,S in enumerate(map(cv,json.load(open('final-candidates-unresolved-5.json')))):
 if i==4:break
 H=list(map(cv,saved[i])) if i in saved else find(S)
 print(i,H,flush=True)
 if H:
  S,T,V,R,W,E=H;assert same(S,T)and gap(S)==gap(T)and edit(T,V)and same(V,R)and gap(V)==gap(R)and edit(R,W)and same(W,E)and gap(W)==gap(E)
  add(V);add(W);J.add(S);A.append([i,H]);json.dump(A,open('agent-base5-last-four.json','w'))
