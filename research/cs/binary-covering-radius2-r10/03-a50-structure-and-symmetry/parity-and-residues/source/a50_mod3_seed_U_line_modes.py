import a50_mod3_seed_structured_flats as M,json,itertools,collections
D=M.span(M.bb);g=[1 if v==0 else -1 for v in M.g];inv=[0]*1024
for i,u in enumerate(M.umap):inv[u]=i
hist=collections.Counter();out=[]
for a,b in itertools.combinations(range(16),2):
 Q=[D[i+(a<<6)]for i in range(64)]+[D[i+(b<<6)]for i in range(64)]
 H=[u^Q[0]for u in Q];K=[u for u in range(1024)if all(not M.parity(u&h)for h in H)]
 S=set(K);xs=[]
 for x in range(1024):
  if x in S:continue
  S.update(x^u for u in K)
  if all(g[inv[x^u]]==g[inv[x]]*(1-2*M.parity(u&Q[0]))for u in K):xs.append(x)
 hist[len(xs)]+=1;out.append((a,b,sorted(Q),xs))
print(hist)
json.dump(out,open('a50-mod3-seed-U-line-modes.json','w'))
