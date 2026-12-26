import json
ix=34
p=list(map(int,open('q5-19profile-reps.txt').read().splitlines()[ix].split()));S=p[1:20];L=[S.index(x)for x in p[20:]];H=[j for j in range(19)if j not in L]
D=json.load(open('q5-19-lowcode-LP-rank1-4-survive-34.json'))[0];C=D['codewords'];r=D['rank'];span=[0];basis=[]
for c in C:
 if c not in span:basis.append(c);span += [x^c for x in span]
assert len(basis)==4
ld=[sum((a>>j&1)<<k for k,a in enumerate(basis))for j in range(7)]
M=list(map(int,open(f'agent-q5-fourier19-all-{ix}.out')));pat={}
for m in M:
 c=sum((1-(m>>j&1))<<k for k,j in enumerate(L));pat.setdefault(c,set()).add(sum((m>>j&1)<<k for k,j in enumerate(H)))
with open('q5-19-direction34-input.txt','w') as f:
 f.write(' '.join(map(str,[r]+[S[j]for j in H]+[S[j]for j in L]+ld))+'\n')
 for ch in range(1,32):
  c=span[ch&15];P=sorted(pat[c]);f.write(' '.join(map(str,[len(P)]+P))+'\n')
print('low dirs',ld)
