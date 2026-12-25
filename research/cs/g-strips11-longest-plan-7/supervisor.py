"""Run selected search and keep the ordinary LTS lease alive while working.
STOP/settled ends the search; network failure is a recorded unknown, not proof.
No lease token printed. One heartbeat at most every 6.5 minutes.
"""
import json,os,signal,subprocess,sys,time,urllib.request,urllib.parse,urllib.error
from pathlib import Path
x=json.loads(Path('planning-lease.private.json').read_text());lease=x['lease'];lastnote=json.loads(Path('note-receipt.json').read_text())['id']
def beat():
    global lastnote
    u='https://lefttosolve.com/api/desk/beat?'+urllib.parse.urlencode({'lease':lease,'since':lastnote})
    try:
        with urllib.request.urlopen(urllib.request.Request(u,method='POST',data=b''),timeout=25)as r:
            body=json.loads(r.read());lastnote=body.get('last_note',body.get('lastNote',lastnote));c=r.status
            # Save contemporaneous public notes only, no credentials.
            Path('latest-notes.json').write_text(json.dumps(body.get('notes',[])))
            print('HEARTBEAT',c,time.strftime('%FT%TZ',time.gmtime()),'last_note',lastnote,flush=True)
            if body.get('stop') or body.get('status') in ('settled','stop','STOP'):return False
            return c==200
    except urllib.error.HTTPError as e:
        print('HEARTBEAT',e.code,flush=True);return False
    except Exception as e:
        print('HEARTBEAT ERROR',type(e).__name__,flush=True);return False
cmd=sys.argv[1:]; print('SUPERVISOR',cmd,flush=True)
if not beat():Path('lease-stop.flag').write_text('Heartbeat failed or stopped\n');sys.exit(1)
env=os.environ.copy();env['PYTHONPATH']='/tmp/cw-sat'
with open('saturated-two-bridge-51.log','w',buffering=1)as f:
    p=subprocess.Popen(cmd,env=env,stdout=f,stderr=subprocess.STDOUT,start_new_session=True)
    start=time.monotonic();last=start
    try:
        while p.poll() is None:
            time.sleep(2)
            if time.monotonic()-last>=390:
                if not beat():
                    Path('lease-stop.flag').write_text('Heartbeat failed or stopped\n')
                    os.killpg(p.pid,signal.SIGTERM);break
                last=time.monotonic()
    finally:
        if p.poll() is None:os.killpg(p.pid,signal.SIGTERM)
        p.wait()
    print('EXIT',p.returncode,'elapsed',time.monotonic()-start,flush=True)
