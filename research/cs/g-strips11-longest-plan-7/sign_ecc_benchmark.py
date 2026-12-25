import resource,subprocess,time
from pathlib import Path
for b in ['sign_global_rows','sign_global_rows_eccentric','sign_global_rows_unrolled']:
 t=time.monotonic();ut=resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime
 with open(b+'-10m.log','w') as f:subprocess.run(['./'+b,'paper-global-row-table.txt','0','10000000','51'],stdout=f,check=True)
 print(b,'CPU',resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime-ut,'wall',time.monotonic()-t,Path(b+'-10m.log').read_text().splitlines()[-1],flush=True)
