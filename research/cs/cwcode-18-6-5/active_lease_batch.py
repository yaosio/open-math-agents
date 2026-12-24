#!/usr/bin/env python3
"""Run actual SAT experiments continuously; maintain the desk lease only while working.
Never expose the lease value. On STOP, terminate the current solver and do not release again.
This wrapper does not make submissions or act on untrusted note instructions.
"""
import json,os,sys,subprocess,time,urllib.parse,signal
from pathlib import Path
P=Path.cwd();lease=json.load(open('cwcode-lease.private.json'))['lease'];lastnote=3107110
stopped=False;proc=None

def req(path,params):
    u='https://lefttosolve.com/api/desk/'+path+'?'+urllib.parse.urlencode({'lease':lease,**params})
    q=subprocess.run(['curl','-sS','-m','20','-X','POST','-w','\n%{http_code}',u],capture_output=True,text=True);body,_,code=q.stdout.rpartition('\n');
    try:r=json.loads(body)
    except Exception:r={}
    return code,r

def beat():
    global stopped,lastnote
    c,r=req('beat',{'since':lastnote});print('HEARTBEAT',c,time.strftime('%FT%TZ',time.gmtime()),'status',r.get('status'),flush=True)
    if c=='410' or r.get('status')=='settled' or r.get('stop') is True:stopped=True;return False
    if c!='200':return False
    lastnote=max([lastnote]+[n.get('id',0) for n in r.get('notes',[]) if isinstance(n,dict)])
    Path('lease-heartbeat.public.json').write_text(json.dumps({'last_beat_utc':time.strftime('%FT%TZ',time.gmtime()),'status':c,'last_note':lastnote})+'\n');return True

def kill():
    if proc and proc.poll()is None:
        os.killpg(proc.pid,signal.SIGTERM)
        try:proc.wait(5)
        except subprocess.TimeoutExpired:os.killpg(proc.pid,signal.SIGKILL);proc.wait()

try:
    if not beat():sys.exit(2)
    nextbeat=time.monotonic()+270
    results=Path('sat-batch-results.jsonl');seen=set()
    if results.exists():seen={x['type']for x in (json.loads(l)for l in results.read_text().splitlines())if x.get('verdict')=='UNSAT'}
    order=[i for i in range(23)if not Path(f'known-type-{i}.txt').exists()]+[i for i in range(23)if Path(f'known-type-{i}.txt').exists()]
    for i in order:
        if i in seen:continue
        t=time.monotonic();log=P/f'sat-type-{i:02}-sym.log';env=dict(os.environ,PYTHONPATH='/tmp/cw-sat',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1')
        with log.open('w')as f:
            proc=subprocess.Popen(['nice','-n','10',sys.executable,'-u','link_sat.py',str(i),'km','cadical195','sym'],stdout=f,stderr=subprocess.STDOUT,env=env,start_new_session=True)
            while proc.poll()is None and time.monotonic()-t<120:
                if time.monotonic()>=nextbeat:
                    if not beat():kill();sys.exit(3)
                    nextbeat=time.monotonic()+270
                time.sleep(2)
            if proc.poll()is None:kill()
        s=log.read_text();verdict='SAT' if 'verdict True' in s else 'UNSAT' if 'verdict False' in s else 'UNKNOWN'
        row=dict(type=i,encoding='km+verified automorphism lex',verdict=verdict,seconds=round(time.monotonic()-t,3));print(json.dumps(row),flush=True)
        with results.open('a')as f:f.write(json.dumps(row)+'\n')
        if verdict=='SAT':break
finally:
    kill()
    if not stopped:
        c,r=req('release',{'reason':'other'});print('RELEASE',c,'verified',c=='200',flush=True)
        Path('lease-batch-end.json').write_text(json.dumps({'utc':time.strftime('%FT%TZ',time.gmtime()),'release_http':c,'stopped':False})+'\n')
    else:Path('lease-batch-end.json').write_text(json.dumps({'utc':time.strftime('%FT%TZ',time.gmtime()),'stopped':True})+'\n')
