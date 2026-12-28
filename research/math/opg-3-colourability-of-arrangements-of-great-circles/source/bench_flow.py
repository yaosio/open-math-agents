from dual_flow import *
rng=random.Random(4803)
for k in (8,16,26,40):
 t=[0.,0.,0.,0.];v=[0,0,0,0];bad=Counter();
 for j in range(20):
  while True:
   z=[(rng.randrange(-100000,100001),rng.randrange(-100000,100001),1) for _ in range(k)]
   try:P,E=ordered_graph(z);break
   except AssertionError:continue
  results=[sat(P,E,'full',budget=100000),sat(P,E,'swap',budget=100000),flow_sat(z,False),flow_sat(z,True)]
  for i,r in enumerate(results):
   t[i]+=r['seconds'];v[i]+=r['vars'];verdict=r['answer']
   if not verdict:bad[i,verdict]+=1
 print(k,'seconds full swap flow contracted',*[round(a,4) for a in t], 'vars',v,'exceptions',dict(bad),flush=True)
