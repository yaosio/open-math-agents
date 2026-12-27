"""Exact integer certificates forcing 0∈T for the eleven surviving histograms."""
import a49_18_rect_farkas as m
import json,sys
old=m.eq
def eq(S,h,V):
 F,f,Do=old(S,h,V);F.append([q[1]for q in V]);f.append(-31)
 return F,f,Do
m.eq=eq
R=json.load(open('a49-18-rect-final-hists.json'));out=[]
if '--replay' in sys.argv:
 R=json.load(open('a49-18-final-T0-certs.json'))
 for x in R:m.verify(x['S'],x['h'],x['cert'])
 print('verified',len(R));sys.exit()
for obj in R:
 S,h=obj['S'],obj['h'];s,c=m.cert(S,h,m.base(S));assert s=='certificate'
 out.append({'S':S,'h':h,'cert':c})
print('forced T contains origin; verified',len(out),'integer certificates')
json.dump(out,open('a49-18-final-T0-certs.json','w'))
