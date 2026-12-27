import json
A=json.load(open('q5-19fourier-avg-certificates.json'));B=json.load(open('q5-19fourier-intersection-certificates.json'));C=[int(x.split()[0])for x in open('agent-q5-fourier19-summary.log')if 'globalpass 0' in x]
print(len(A),len(B),len(C),sorted(set(range(50))-set(map(int,A))-set(map(int,B))-set(C)))
R=19;K=7;reps=[list(map(int,l.split()))for l in open('q5-19profile-reps.txt')]
for i,c in A.items():
 idx=int(i);P=reps[idx];S=P[1:20];L=set(P[20:]);target=[15 if x in L else 7 for x in S]
 w=c['w'];M=list(map(int,open(f'agent-q5-fourier19-all-{i}.out')));mx=max(sum(w[j]for j in range(R)if m>>j&1)for m in M);lhs=sum(x*y for x,y in zip(w,target));assert mx==c['max'] and lhs==c['lhs'] and lhs>31*mx
for i,c in B.items():
 idx=int(i);P=reps[idx];S=P[1:20];L=set(P[20:]);codim=[1 if x in L else 2 for x in S]
 for mask,w,t in c['weights']:
  k=mask.bit_count();assert k==1 or w>=0
  dim=5-sum(codim[j]for j in range(R)if mask>>j&1);assert t==(1<<dim)-1
 M=list(map(int,open(f'agent-q5-fourier19-all-{i}.out')));mx=max(sum(w for mask,w,t in c['weights']if m&mask==mask)for m in M);lhs=sum(w*t for mask,w,t in c['weights']);assert mx==c['max'] and lhs==c['lhs'] and lhs>31*mx
print('independent exact certificates OK')
