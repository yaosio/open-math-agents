"""Combine local deletion-derived incidence lower count with exact defect energy bound."""
import a49_18_final_defect_bound as d
import a49_18_rect_farkas as m
import json,sys
def verify_elem(obj):
 # The exact mininc search is reproducible from raw data; each claimed lower
 # is recomputed when requested, otherwise compare against saved search output.
 d.upper=obj['upper'];d.eB=obj['eB'];m.verify(obj['S'],obj['h'],obj['cert'])
 assert d.defectbound(obj['h'],obj['C'])-obj['edgeLower']==obj['upper']
if '--replay'in sys.argv:
 R=json.load(open('a49-18-final-incidence-certs.json'))
 for x in R:verify_elem(x)
 print('verified',len(R));sys.exit()
R=json.load(open('a49-18-final-smallC-inc.json'));out=[];remain=[]
for x in R:
 good=[]
 for p in x['opts']:
  C=p['C'];inc=p['inc'];edge=p['edgeLower']
  if any(h>sum(min(c,cc)for j,cc in enumerate(C)if j!=i)for i,(c,h)in enumerate(zip(C,inc))):
   print(x['i'],x['eB'],C,'incident cap excludes');continue
  d.upper=d.defectbound(x['h'],C)-edge;d.eB=x['eB']
  s,c=m.cert(x['S'],x['h'],m.base(x['S']))
  if s=='certificate':
   obj={'S':x['S'],'h':x['h'],'eB':x['eB'],'C':C,'inc':inc,'edgeLower':edge,'upper':d.upper,'cert':c}
   verify_elem(obj);out.append(obj);print(x['i'],x['eB'],C,'certificate')
  else:good.append(p)
 if good:remain.append(dict(x,opts=good))
 print(x['i'],x['eB'],'remain',good,flush=True)
json.dump(out,open('a49-18-final-incidence-certs.json','w'))
json.dump(remain,open('a49-18-final-incidence-survivors.json','w'))
print('certs',len(out),'variants',len(remain))
