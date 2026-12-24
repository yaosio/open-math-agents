import subprocess,sys,resource,time,pathlib,json
root=pathlib.Path.cwd();file=sys.argv[1];script=sys.argv[2]if len(sys.argv)>2 else './runlean-6000.sh';t=time.monotonic()
with open(file+'.measure.log','w')as f:
 rc=subprocess.run([script,str(root/(file+'.lean'))],stdout=f,stderr=subprocess.STDOUT).returncode
r=resource.getrusage(resource.RUSAGE_CHILDREN)
row={'file':file,'exit':rc,'wall':time.monotonic()-t,'cpu':r.ru_utime+r.ru_stime,'maxRSSKiB':r.ru_maxrss}
print(json.dumps(row),flush=True)
