"""Exact upper bound on C^2 via exceptional labeled square counts; certify incompatible histograms."""
import a49_18_rect_farkas as m,json
from itertools import combinations
from collections import Counter
oldbase=m.base;oldeq=m.eq
upper=0;eB=0
def parts(r,cap=8):
 if r==0:yield []
 else:
  for a in range(1,min(r,cap)+1):
   for p in parts(r-a,a):yield [a]+p
def defectbound(h,C):
 Ds=[(i+1)//2 for i,n in enumerate(h)if (i+1)%2 for _ in range(n)]
 Do=[(i+1)//2 for i,n in enumerate(h)if not (i+1)%2 for _ in range(n)]
 j=sum(Ds);r=sum(Do);assert sum(C)==r
 # all defective S wedges have opposite outside S, and an external pair
 # of shift positions consumes at most min(D_i,D_j) rectangles.
 fsmin=sum(x*(2*x+1)for x in Do)-2*sum(min(a,b)for a,b in combinations(Do,2))
 return 18+2*j+sum(x*x for x in Ds)+(sum(x*(2*x+1)for x in C)-fsmin)//2+sum(x*x for x in C)
def base(S):
 V,A,b=oldbase(S);A.append([q[4]**2 for q in V]);b.append(512*upper-32**2)
 return V,A,b
def eq(S,h,V):
 F,f,Do=oldeq(S,h,V);F.extend([[q[1]for q in V],[q[0]*q[5]for q in V]]);f.extend([481,512*eB-18*46]);return F,f,Do
m.base=base;m.eq=eq
if __name__=='__main__':
 import sys
 if '--replay'in sys.argv:
  R=json.load(open('a49-18-final-defect-certs.json'))
  for x in R:
   upper=x['upper'];eB=x['eB'];assert upper==max(defectbound(x['h'],C)for C in x['partitions']);m.verify(x['S'],x['h'],x['cert'])
  print('replay',len(R));sys.exit()
 R=json.load(open('a49-18-rect-final-hists.json'));out=[];remain=[]
 for i,o in enumerate(R):
  S,h=o['S'],o['h'];dout=sum((a+1)//2*n for a,n in enumerate(h)if not (a+1)%2)
  options=list(parts(dout))
  for eB in ([0,2]if i in(1,3,4)else[0]):
   # Test descending max upper: feasible high partitions remain, one cert for all lower.
   opts=sorted(options,key=lambda p:defectbound(h,p),reverse=True);surv=[]
   for k,C in enumerate(opts):
    upper=defectbound(h,C);s,c=m.cert(S,h,m.base(S))
    if s=='certificate':
     out.append({'S':S,'h':h,'upper':upper,'eB':eB,'partitions':opts[k:],'cert':c});break
    surv.append(C)
   print(i,eB,'Dout',dout,'partitions',len(opts),'remaining',len(surv),surv,flush=True)
   if surv:remain.append({'i':i,'S':S,'h':h,'eB':eB,'partitions':surv})
 json.dump(out,open('a49-18-final-defect-certs.json','w'));json.dump(remain,open('a49-18-final-defect-survivors.json','w'))
 print('certs',len(out),'remaining hist/eB',len(remain))
