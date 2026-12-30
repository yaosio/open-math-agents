"""Greedy lex-decreasing actual word phase improvement, preserving anchors.
Input full phase lines n followed by signed SAT variable IDs. Output word-only phases.
A near100 may still have an internal conflict; no false construction claim."""
import sys,itertools as I
from pathlib import Path
OFF=42642; V=2187; prot={0,13,32,42,47,61,62,73,75}
W=list(I.product(range(3),repeat=7));ix={w:i for i,w in enumerate(W)}
N=[]
for x in W:
 a=set()
 for k in (1,2):
  for t in I.combinations(range(7),k):
   for u in I.product(*[[z for z in range(3) if z!=x[i]] for i in t]):
    y=list(x)
    for i,z in zip(t,u):y[i]=z
    a.add(ix[tuple(y)])
 assert len(a)==98;N.append(a)
q=list(map(int,Path(sys.argv[1]).read_text().split()));at=0;A=[]
while at<len(q):
 n=q[at];at+=1;v=q[at:at+n];at+=n;C={x-OFF-1 for x in v if OFF<x<=OFF+V};A.append(C)
def viol(C):
 M=max(C-prot,default=-1);return sum(x not in C and x<M and not (N[x]&C&{y for y in C if y<x or y in prot}) and len(N[x]&C)<2 for x in range(V))
def bad(C):return sum(len(N[x]&C) for x in C)//2
for C in A:
 print('size',len(C),'anchors',sorted(C&prot),'conflicts',bad(C),'lex violations',viol(C));old=set(C);swaps=0
 while True:
  move=None
  for x in range(V):
   if x in C:continue
   b=N[x]&C
   if len(b)==1:
    y=next(iter(b));
    if y>x and y not in prot:move=(x,y);break
   elif not b:
    yy=[y for y in C-prot if y>x]
    if yy:move=(x,max(yy));break
  if move is None:break
  x,y=move;C.remove(y);C.add(x);swaps+=1
 print('lex closure swaps',swaps,'conflicts',bad(C),'violations',viol(C),'overlap',len(C&old))
 if len(C)==100 and bad(C)==0:Path('/tmp/a373-global100-lex-exchange-ANSWER.txt').write_text(''.join(f'{x}\n' for x in sorted(C)))
with open(sys.argv[2],'w') as f:
 for C in A:f.write(str(V)+' '+' '.join(str((1 if x in C else -1)*(OFF+x+1)) for x in range(V))+'\n')
