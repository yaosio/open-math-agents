import pathlib,time,re,shutil,subprocess,hashlib,json
P=pathlib.Path.cwd();D=P/'alt-final';D.mkdir(exist_ok=True)
while True:
 log=(P/'third-cover-full.log').read_text()
 m=re.search(r'TOTAL (\d+) refuted (\d+) alive (\d+) nodes (\d+) timeouts (\d+)',log)
 if m:break
 if 'FOUND ' in log:raise RuntimeError('Candidate found, verify before proceeding')
 time.sleep(2)
n,b,c,d,e=map(int,m.groups());assert n==20865==b+c
# Wait for the producing C++ process to flush the final unknowns file.
for i in range(30):
 if len((P/'third-cover-pilot-unknown.txt').read_text().splitlines())==c:break
 time.sleep(1)
else:raise RuntimeError('Unknown output not flushed or mismatched')
shutil.copy(P/'third-cover-pilot-unknown.txt',D/'input.txt');shutil.copy(P/'pair-flags.txt',D/'pair-flags.txt')
print(json.dumps(dict(original_checked=n,original_refuted=b,original_unknown=c,input_sha256=hashlib.sha256((D/'input.txt').read_bytes()).hexdigest())),flush=True)
t=time.monotonic()
with (D/'hybrid.log').open('w')as f:rc=subprocess.run(['nice','-n','10',str(P/'glue_third_hybrid'),'1','0','5000000','input.txt'],cwd=D,stdout=f,stderr=subprocess.STDOUT).returncode
z=re.search(r'TOTAL (\d+) refuted (\d+) alive (\d+) nodes (\d+) timeouts (\d+)',(D/'hybrid.log').read_text());assert z
a,b,c,d,e=map(int,z.groups());assert a==len((D/'input.txt').read_text().splitlines())==b+c and len((D/'third-hybrid-unknown.txt').read_text().splitlines())==c
print(json.dumps(dict(checked=a,refuted=b,alive=c,nodes=d,timeouts=e,seconds=round(time.monotonic()-t,3),rc=rc)),flush=True)
