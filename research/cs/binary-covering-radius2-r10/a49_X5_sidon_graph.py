from a49_X5_mB2_plane_group import solve
import json,time,collections
D=json.load(open('a49-X5-rank3-odd-parity-verified-rem.json'));out={}
for S,H in D.items():
 rem=[];st=collections.Counter()
 for h in H:
  t=time.monotonic();ok,n=solve(int(S),h,[],cap=100000)
  st[ok]+=1
  if ok is False:print('EXCLUDE',S,h[:4],n,round(time.monotonic()-t,4),flush=True)
  else:rem.append(h)
 print(S,len(H),'->',len(rem),st,flush=True);out[S]=rem
json.dump(out,open('a49-X5-sidon-graph-rem.json','w'))
