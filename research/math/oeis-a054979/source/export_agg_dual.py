"""Translate solver-indexed certificate into self-describing inequalities."""
from log_lp_agg import *
def export(src,dst):
 C=json.load(open(src))
 _,_,vars,costs,rows,_=get_rows(C['cutoff'],C['groups'])
 out=[]
 for i,y in C['dual']:
    J,V,b=rows[i]
    out.append({'multiplier':y,'rhs':b,'terms':[[*vars[j],v] for j,v in zip(J,V)]})
 json.dump({'cutoff':C['cutoff'],'scale':SCALE,'dual_denom':C['dual_denom'],'excluded_through':C['excluded_through'],'rows':out},open(dst,'w'),separators=(',',':'))
if __name__=='__main__':export(sys.argv[1],sys.argv[2])
