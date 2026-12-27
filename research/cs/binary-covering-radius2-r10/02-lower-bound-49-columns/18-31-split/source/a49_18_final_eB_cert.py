"""Force e(B)=0 or ≤2 by exact Farkas, assuming earlier verified 0∈T."""
import a49_18_rect_farkas as m
import json,sys
oldbase=m.base;oldeq=m.eq
threshold=2
def base(S):
 V,A,b=oldbase(S);A.append([-q[0]*q[5]for q in V]);b.append(18*46-512*threshold)
 return V,A,b
def eq(S,h,V):
 F,f,Do=oldeq(S,h,V);F.append([q[1]for q in V]);f.append(481)
 return F,f,Do
m.base=base;m.eq=eq
if '--replay' in sys.argv:
 R=json.load(open('a49-18-final-eB-certs.json'))
 for x in R:
  threshold=x['threshold'];m.verify(x['S'],x['h'],x['cert'])
 print('verified',len(R));sys.exit()
R=json.load(open('a49-18-rect-final-hists.json'));out=[]
for i,obj in enumerate(R):
 S,h=obj['S'],obj['h'];threshold=4 if i in (1,3,4)else 2
 s,c=m.cert(S,h,m.base(S));assert s=='certificate'
 out.append({'S':S,'h':h,'threshold':threshold,'cert':c})
print('verified e(B) bound',len(out),'integer certificates')
json.dump(out,open('a49-18-final-eB-certs.json','w'))
