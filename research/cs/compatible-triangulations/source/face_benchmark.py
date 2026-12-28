from pathlib import Path
p=Path(__file__).resolve().parent.parent
exec((p/'source/twin_search.py').read_text().split('t=time.perf_counter()')[0])
n=18;A=[clone(P0,i,n-9,1000+n*17+i) for i in range(3,9)];B=[clone(Q0,j,n-9,2000+n*17+j) for j in range(3,9)]
count=0
for i,P in enumerate(A):
 for j,Q in enumerate(B):
  if fan_possible(P,Q):continue
  root=not bool(roottypes(P)&roottypes(Q))
  first=sat_compat(P,Q,budget=30000,forbid_fan=True,forbid_root=root)
  second=sat_compat(P,Q,budget=30000,forbid_fan=True,forbid_root=root,local_faces=True)
  print('pair',i,j,'base',first[0],first[1],first[2].get('conflicts'),'face',second[0],second[1],second[2].get('conflicts'),flush=True)
  if second[0] is False:
   full=sat_compat(P,Q,budget=300000,local_faces=True)
   print('possible counterexample full',full[:3],flush=True)
   if full[0] is False:(p/'potential_counterexample.json').write_text(json.dumps({'P':P,'Q':Q}));raise SystemExit
  count+=1
  if count>=8:raise SystemExit
