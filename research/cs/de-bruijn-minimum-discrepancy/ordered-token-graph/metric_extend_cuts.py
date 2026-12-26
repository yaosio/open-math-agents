from metric_extend import *
from metric_cuts import solve
f=sys.argv[1];n=int(sys.argv[2]);d=extract(f,n);S=sorted((states(D,n),a,D)for a,D in extend(d,n));i=int(sys.argv[3]);s,a,D=S[i];print('metric extension',i,'of',len(S),'states',s,'a',a,flush=True);solve(len(D),n,'oldextend',i,False,float(sys.argv[4]),int(sys.argv[5]),D)
